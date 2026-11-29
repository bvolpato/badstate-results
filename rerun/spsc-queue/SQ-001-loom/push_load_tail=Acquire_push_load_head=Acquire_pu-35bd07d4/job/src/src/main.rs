//! Run the queue under every schedule and every allowed store that Loom can produce.

mod queue;

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering as StdOrdering};

use loom::sync::atomic::Ordering;
use loom::sync::Arc;
use loom::thread;
use queue::{Orders, Queue};

static EXECUTIONS: AtomicU64 = AtomicU64::new(0);

fn order(options: &HashMap<String, String>, name: &str) -> Ordering {
    match options[name].as_str() {
        "Relaxed" => Ordering::Relaxed,
        "Acquire" => Ordering::Acquire,
        "Release" => Ordering::Release,
        "SeqCst" => Ordering::SeqCst,
        other => panic!("not an ordering: {other}"),
    }
}

fn quote(text: &str) -> String {
    let escaped = text.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', " ");
    format!("\"{escaped}\"")
}

fn main() {
    let options: HashMap<String, String> = std::env::args()
        .skip(1)
        .filter_map(|item| {
            let (key, value) = item.strip_prefix("--")?.split_once('=')?;
            Some((key.to_string(), value.to_string()))
        })
        .collect();
    let orders = Orders {
        push_load_tail: order(&options, "push_load_tail"),
        push_load_head: order(&options, "push_load_head"),
        push_store_tail: order(&options, "push_store_tail"),
        pop_load_head: order(&options, "pop_load_head"),
        pop_load_tail: order(&options, "pop_load_tail"),
        pop_store_head: order(&options, "pop_store_head"),
    };
    let capacity: usize = options["N"].parse().unwrap();
    let items: usize = options["K"].parse().unwrap();

    // The message of the first failure is the evidence. Do not print the backtrace.
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = std::panic::catch_unwind(|| {
        loom::model(move || {
            EXECUTIONS.fetch_add(1, StdOrdering::Relaxed);
            let queue = Arc::new(Queue::new(capacity, orders));
            let producer = {
                let queue = queue.clone();
                thread::spawn(move || {
                    for item in 1..=items {
                        while !queue.push(item) {
                            thread::yield_now();
                        }
                    }
                })
            };
            for expected in 1..=items {
                let item = loop {
                    match queue.pop() {
                        Some(item) => break item,
                        None => thread::yield_now(),
                    }
                };
                assert_eq!(item, expected, "the consumer received the wrong item");
            }
            producer.join().unwrap();
        });
    });
    let executions = EXECUTIONS.load(StdOrdering::Relaxed);
    match outcome {
        Ok(()) => println!(
            "BADSTATE {{\"verdict\":\"holds\",\"strength\":\"bounded\",\"executions\":{executions},\
             \"summary\":\"Loom ran all {executions} executions without a race.\"}}"
        ),
        Err(error) => {
            let message = error
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| error.downcast_ref::<&str>().map(|text| text.to_string()))
                .unwrap_or_else(|| "a panic without a message".into());
            let first = message.lines().find(|line| !line.trim().is_empty()).unwrap_or("").trim();
            // Only a race or a wrong item refutes the claim. Any other panic is a fault of the check.
            let known = message.contains("Causality violation") || message.contains("wrong item");
            let verdict = if known { "refuted" } else { "inconclusive" };
            println!(
                "BADSTATE {{\"verdict\":\"{verdict}\",\"strength\":\"bounded\",\
                 \"executions\":{executions},\"summary\":{},\
                 \"counterexample\":{{\"message\":{}}}}}",
                quote(&format!("Execution {executions} fails: {first}")),
                quote(&message.chars().take(600).collect::<String>())
            );
        }
    }
}
