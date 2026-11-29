//! Does the real `raft` crate keep the promises of Raft, if the network and the machines do not?
//!
//! A run has several nodes, each with a disk. A random choice delivers, repeats, or loses a message, starts
//! an election, adds an entry, or restarts a node. A restart can also come between the messages that a node
//! may send at once and its write to disk. A node then keeps only what is on its disk.
//!
//! Two promises are checked after each step:
//!   1. A term has at most one leader.
//!   2. All nodes apply the same entry at one place, also after restarts.
//!
//! `--mutate` breaks one rule on purpose, so that the check must fail.

use raft::prelude::*;
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::collections::BTreeMap;

/// Where the last panic came from.
static PLACE: std::sync::Mutex<String> = std::sync::Mutex::new(String::new());

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 16
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct Sim {
    nodes: BTreeMap<u64, RawNode<MemStorage>>,
    disks: BTreeMap<u64, MemStorage>,
    net: Vec<Message>,
    leaders: BTreeMap<u64, u64>,
    applied: BTreeMap<u64, (u64, Vec<u8>)>,
    story: Vec<(String, u64, String)>,
    rng: Rng,
    pre_vote: bool,
    mutate: String,
    restarts: u64,
    commits: u64,
}

fn start(id: u64, disk: &MemStorage, pre_vote: bool) -> RawNode<MemStorage> {
    // The harness starts elections. The random timer of the crate would make runs differ.
    let config = Config { id, election_tick: 1_000_000, heartbeat_tick: 1, pre_vote, max_size_per_msg: 64, max_inflight_msgs: 4, ..Default::default() };
    let logger = slog::Logger::root(slog::Discard, slog::o!());
    RawNode::new(&config, disk.clone(), &logger).unwrap()
}

impl Sim {
    fn new(size: u64, seed: u64, mutate: &str) -> Self {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        for _ in 0..8 {
            rng.next();
        }
        let pre_vote = rng.below(2) == 0;
        let ids: Vec<u64> = (1..=size).collect();
        let disks: BTreeMap<u64, MemStorage> = ids.iter().map(|id| (*id, MemStorage::new_with_conf_state((ids.clone(), vec![])))).collect();
        let nodes = ids.iter().map(|id| (*id, start(*id, &disks[id], pre_vote))).collect();
        Sim { nodes, disks, net: vec![], leaders: BTreeMap::new(), applied: BTreeMap::new(), story: vec![], rng, pre_vote, mutate: mutate.into(), restarts: 0, commits: 0 }
    }

    fn tell(&mut self, what: &str, id: u64, text: String) {
        self.story.push((what.into(), id, text));
    }

    fn restart(&mut self, id: u64) {
        self.restarts += 1;
        let disk = self.disks[&id].clone();
        let disk_view = disk.clone();
        {
            let mut hard = disk.rl().hard_state().clone();
            match self.mutate.as_str() {
                "forget-vote" => hard.vote = 0,
                "forget-term" => {
                    // It still knows the term of its last entry.
                    let last = raft::Storage::last_index(&disk_view).unwrap();
                    hard.term = raft::Storage::term(&disk_view, last).unwrap();
                    hard.vote = 0;
                }
                _ => {}
            }
            disk.wl().set_hardstate(hard);
        }
        self.nodes.insert(id, start(id, &disk, self.pre_vote));
        self.tell("Restart", id, format!("Node {id} restarts. It keeps what is on its disk."));
    }

    fn apply(&mut self, id: u64, entries: Vec<Entry>) -> Result<(), String> {
        for entry in entries {
            self.commits += 1;
            let found = (entry.term, entry.data.to_vec());
            let text = format!("Node {id} applies entry {} of term {}.", entry.index, entry.term);
            self.tell("Apply", id, text);
            if let Some(old) = self.applied.get(&entry.index) {
                if *old != found {
                    return Err(format!("entry {} of term {} was applied before as an entry of term {}", entry.index, entry.term, old.0));
                }
            } else {
                self.applied.insert(entry.index, found);
            }
        }
        Ok(())
    }

    fn send(&mut self, messages: Vec<Message>) {
        self.net.extend(messages);
    }

    /// What an application does after each step: write, send, and apply.
    fn settle(&mut self, id: u64) -> Result<(), String> {
        while self.nodes[&id].has_ready() {
            let mut ready = self.nodes.get_mut(&id).unwrap().ready();
            let now = ready.take_messages();
            self.send(now);
            let committed = ready.take_committed_entries();
            self.apply(id, committed)?;
            // The machine can stop before the write.
            if self.rng.below(60) == 0 {
                self.tell("Stop", id, format!("Node {id} stops before its write to disk."));
                if self.mutate == "send-first" {
                    let early = ready.take_persisted_messages();
                    self.send(early);
                }
                self.restart(id);
                return Ok(());
            }
            let disk = self.disks[&id].clone();
            {
                let mut core = disk.wl();
                let entries = ready.take_entries();
                if !entries.is_empty() {
                    core.append(&entries).unwrap();
                }
                if let Some(hard) = ready.hs() {
                    core.set_hardstate(hard.clone());
                }
            }
            let later = ready.take_persisted_messages();
            self.send(later);
            let mut light = self.nodes.get_mut(&id).unwrap().advance(ready);
            if let Some(commit) = light.commit_index() {
                disk.wl().mut_hard_state().commit = commit;
            }
            let more = light.take_messages();
            self.send(more);
            let committed = light.take_committed_entries();
            self.apply(id, committed)?;
            self.nodes.get_mut(&id).unwrap().advance_apply();
        }
        Ok(())
    }

    fn step(&mut self) -> Result<(), String> {
        let size = self.nodes.len() as u64;
        let id = 1 + self.rng.below(size);
        match self.rng.below(100) {
            0..=5 => {
                let _ = self.nodes.get_mut(&id).unwrap().campaign();
                self.tell("Campaign", id, format!("Node {id} starts an election."));
            }
            6..=15 => {
                let leaders: Vec<u64> = self.nodes.iter().filter(|(_, node)| node.raft.state == StateRole::Leader).map(|(id, _)| *id).collect();
                if let Some(leader) = leaders.get(self.rng.below(leaders.len().max(1) as u64) as usize) {
                    let data = self.rng.next().to_le_bytes().to_vec();
                    let _ = self.nodes.get_mut(leader).unwrap().propose(vec![], data);
                    self.tell("Propose", *leader, format!("The leader {leader} adds an entry."));
                    return self.after(*leader);
                }
            }
            16..=23 => {
                self.nodes.get_mut(&id).unwrap().tick();
            }
            24..=25 => self.restart(id),
            26..=31 if !self.net.is_empty() => {
                let at = self.rng.below(self.net.len() as u64) as usize;
                self.net.swap_remove(at);
            }
            _ if !self.net.is_empty() => {
                // An old message can come late, and a message can come twice.
                let at = if self.rng.below(4) == 0 { self.rng.below(self.net.len() as u64) as usize } else { self.net.len() - 1 - self.rng.below(self.net.len().min(6) as u64) as usize };
                let message = if self.rng.below(12) == 0 { self.net[at].clone() } else { self.net.remove(at) };
                let (to, from, kind, term) = (message.to, message.from, message.get_msg_type(), message.term);
                let mut message = message;
                if self.mutate == "old-terms" && term != 0 {
                    message.term = message.term.max(self.nodes[&to].raft.term);
                }
                let _ = self.nodes.get_mut(&to).unwrap().step(message);
                self.tell("Deliver", to, format!("Node {to} gets {kind:?} of term {term} from node {from}."));
                return self.after(to);
            }
            _ => {}
        }
        self.after(id)
    }

    fn after(&mut self, id: u64) -> Result<(), String> {
        // A leader can stop in its first write, so it counts before it writes.
        self.note_leader(id)?;
        self.settle(id)?;
        self.note_leader(id)?;
        if self.net.len() > 60 {
            self.net.drain(0..20);
        }
        Ok(())
    }

    fn note_leader(&mut self, id: u64) -> Result<(), String> {
        let raft = &self.nodes[&id].raft;
        if raft.state == StateRole::Leader {
            let term = raft.term;
            match self.leaders.get(&term).copied() {
                Some(other) if other != id => return Err(format!("term {term} has two leaders: node {other} and node {id}")),
                Some(_) => {}
                None => {
                    self.leaders.insert(term, id);
                    self.tell("Lead", id, format!("Node {id} leads term {term}."));
                }
            }
        }
        Ok(())
    }
}

fn main() {
    let option = |name: &str, usual: &str| std::env::args().find_map(|word| word.strip_prefix(&format!("--{name}=")).map(String::from)).unwrap_or_else(|| usual.into());
    let (runs, steps, size): (u64, u64, u64) = (option("runs", "2000").parse().unwrap(), option("steps", "400").parse().unwrap(), option("nodes", "3").parse().unwrap());
    let (seed, mutate): (u64, String) = (option("seed", "1").parse().unwrap(), option("mutate", "none"));
    let (mut commits, mut elections, mut restarts) = (0, 0, 0);
    std::panic::set_hook(Box::new(|info| *PLACE.lock().unwrap() = info.location().map(|place| place.to_string()).unwrap_or_default()));
    for run in 0..runs {
        let mut sim = Sim::new(size, seed * 1_000_003 + run, &mutate);
        for at in 0..steps {
            // A node that stops itself is a fault too.
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sim.step())).unwrap_or_else(|reason| {
                let place = PLACE.lock().unwrap().clone();
                if !place.contains("/raft-0.7.0/") {
                    eprintln!("the harness stopped at {place}");
                    std::process::exit(3);
                }
                let text = reason.downcast_ref::<String>().cloned().or_else(|| reason.downcast_ref::<&str>().map(|text| text.to_string()));
                Err(format!("a node stopped itself: {}", text.unwrap_or_default()))
            });
            if let Err(fault) = outcome {
                let story: Vec<String> = sim.story.iter().rev().take(40).rev().map(|(what, id, text)| format!("{{\"action\": {what:?}, \"actor\": \"node {id}\", \"text\": {text:?}}}")).collect();
                println!(
                    "BADSTATE {{\"verdict\": \"refuted\", \"strength\": \"sampled\", \"summary\": {:?}, \"cases\": {}, \"seed\": {seed}, \"counterexample\": {{\"run\": {run}, \"step\": {at}, \"fault\": {fault:?}}}, \"steps\": [{}], \"violated\": {:?}}}",
                    format!("Run {run} broke a promise after {at} steps: {fault}."), run + 1, story.join(", "),
                    if fault.contains("leaders") { "one leader per term" } else if fault.contains("stopped itself") { "a node keeps running" } else { "equal entries" }
                );
                return;
            }
        }
        commits += sim.commits;
        elections += sim.leaders.len() as u64;
        restarts += sim.restarts;
    }
    println!(
        "BADSTATE {{\"verdict\": \"holds\", \"strength\": \"sampled\", \"summary\": {:?}, \"cases\": {runs}, \"seed\": {seed}}}",
        format!("{runs} runs of {steps} steps with {size} nodes: {elections} elections, {commits} applied entries, {restarts} restarts. No promise was broken.")
    );
}
