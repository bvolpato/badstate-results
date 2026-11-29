import Raft.Inv
namespace Raft

theorem termAt_end (l : Log) (e : Entry) : termAt (l ++ [e]) (l.length + 1) = e.term := by
  simp [termAt]

theorem termAt_front (l : Log) (e : Entry) (i : Nat) (h : i ≤ l.length) : termAt (l ++ [e]) i = termAt l i :=
  (termAt_prefix (List.prefix_append l [e]) i h).symm

theorem keepsPropose : KeepsPropose := by
  intro S _ Q s c x meet inv hl
  obtain ⟨wonC, eq⟩ := inv.lead c hl
  generalize hL : s.log c ++ [⟨s.term c, x⟩] = L
  have ext : s.log c <+: L := by rw [← hL]; exact List.prefix_append _ _
  have llen : L.length = (s.log c).length + 1 := by rw [← hL]; simp
  have lend : termAt L ((s.log c).length + 1) = s.term c := by rw [← hL]; exact termAt_end _ _
  have lfront : ∀ i, i ≤ (s.log c).length → termAt L i = termAt (s.log c) i := fun i h =>
    (termAt_prefix ext i h).symm
  generalize hs : ({ s with log := put s.log c L, book := put s.book (s.term c) L } : State S) = u
  have logC : u.log c = L := by subst hs; simp [put]
  have log : ∀ d, d ≠ c → u.log d = s.log d := by intro d h; subst hs; simp [put, h]
  have bookT : u.book (s.term c) = L := by subst hs; simp [put]
  have book : ∀ k, k ≠ s.term c → u.book k = s.book k := by intro k h; subst hs; simp [put, h]
  have won : u.won = s.won := by subst hs; rfl
  have term : u.term = s.term := by subst hs; rfl
  have acks : u.acks = s.acks := by subst hs; rfl
  have asks : u.asks = s.asks := by subst hs; rfl
  have grants : u.grants = s.grants := by subst hs; rfl
  have ballot : u.ballot = s.ballot := by subst hs; rfl
  have voted : u.voted = s.voted := by subst hs; rfl
  have sent : u.sent = s.sent := by subst hs; rfl
  have commit : u.commit = s.commit := by subst hs; rfl
  have role : u.role = s.role := by subst hs; rfl
  have grow : ∀ k, s.book k <+: u.book k := by
    intro k; by_cases e : k = s.term c
    · rw [e, bookT, ← eq]; exact ext
    · rw [book k e]; exact List.prefix_refl _
  have more : ∀ d, s.log d <+: u.log d := by
    intro d; by_cases e : d = c
    · rw [e, logC]; exact ext
    · rw [log d e]; exact List.prefix_refl _
  have g : Grow s u := by
    refine ⟨by rw [term]; exact fun _ => Nat.le_refl _, by rw [won]; exact fun _ h => h, grow, ?_, ?_⟩
    · rw [acks]; exact fun _ _ _ h => h
    · rw [acks]; exact fun _ _ _ h => .inl h
  clear hs
  have good : Good u L := by
    intro i hi
    by_cases e : i = (s.log c).length
    · subst e
      rw [lend, bookT, ← llen, List.take_length, won, wonC]
      exact ⟨List.prefix_refl _, by simp⟩
    · have old := g.good (inv.goodLog c) i (by omega)
      rw [lfront (i + 1) (by omega)]
      refine ⟨?_, old.2⟩
      obtain ⟨z, hz⟩ := ext
      rw [← hz, List.take_append_of_le_length (by omega)]
      exact old.1
  have mono : Mono L := by
    intro i j le hj
    by_cases e : j = (s.log c).length + 1
    · subst e; rw [lend]
      by_cases e' : i = (s.log c).length + 1
      · rw [e', lend]; exact Nat.le_refl _
      · rw [lfront i (by omega), (inv.lead c hl).2]; exact inv.termBook (s.term c) i
    · rw [lfront i (by omega), lfront j (by omega)]; exact inv.monoLog c i j le (by omega)
  have bound : ∀ i, termAt L i ≤ s.term c := by
    intro i
    by_cases e : i ≤ (s.log c).length
    · rw [lfront i e, (inv.lead c hl).2]; exact inv.termBook (s.term c) i
    · by_cases e' : i = (s.log c).length + 1
      · rw [e', lend]; exact Nat.le_refl _
      · rw [termAt_big _ _ (by omega)]; exact Nat.zero_le _
  constructor
  case grantTerm => rw [grants, term, voted]; exact inv.grantTerm
  case grantOne => rw [grants]; exact inv.grantOne
  case grantAsk => rw [grants, asks, ballot]; exact inv.grantAsk
  case askTerm => rw [asks, term]; exact inv.askTerm
  case askOne => rw [asks]; exact inv.askOne
  case cand =>
    intro d hd
    rw [role] at hd
    have ne : d ≠ c := by intro e; subst e; rw [hl] at hd; cases hd
    rw [asks, term, won, log d ne]; exact inv.cand d hd
  case wonQuorum => rw [won, grants]; exact inv.wonQuorum
  case wonTerm => rw [won, term]; exact inv.wonTerm
  case bookNone =>
    intro k h; rw [won] at h
    rw [book k (by intro e; rw [e, wonC] at h; cases h)]; exact inv.bookNone k h
  case lead =>
    intro d hd
    rw [role] at hd; rw [won, term]
    obtain ⟨a, b⟩ := inv.lead d hd
    by_cases e : d = c
    · subst e; rw [logC, bookT]; exact ⟨a, rfl⟩
    · have ne : s.term d ≠ s.term c := by
        intro h; rw [h, wonC] at a; exact e (Option.some.inj a).symm
      rw [log d e, book _ ne]; exact ⟨a, b⟩
  case goodLog =>
    intro d; by_cases e : d = c
    · rw [e, logC]; exact good
    · rw [log d e]; exact g.good (inv.goodLog d)
  case goodBallot => rw [ballot]; exact fun k v => g.good (inv.goodBallot k v)
  case goodBook =>
    intro k; by_cases e : k = s.term c
    · rw [e, bookT]; exact good
    · rw [book k e]; exact g.good (inv.goodBook k)
  case monoLog =>
    intro d; by_cases e : d = c
    · rw [e, logC]; exact mono
    · rw [log d e]; exact inv.monoLog d
  case monoBallot => rw [ballot]; exact inv.monoBallot
  case monoBook =>
    intro k; by_cases e : k = s.term c
    · rw [e, bookT]; exact mono
    · rw [book k e]; exact inv.monoBook k
  case late =>
    intro d i hd lt
    rw [role] at hd
    have ne : d ≠ c := by intro e; subst e; rw [hl] at hd; cases hd
    rw [term, log d ne] at lt; rw [grants, term]
    exact inv.late d i hd lt
  case termBook =>
    intro k i; by_cases e : k = s.term c
    · rw [e, bookT]; exact bound i
    · rw [book k e]; exact inv.termBook k i
  case sent =>
    rw [sent, won]
    intro k p j es m h
    obtain ⟨a, b, c', d, e⟩ := inv.sent k p j es m h
    refine ⟨a, Nat.le_trans b (grow k).length_le, ?_, ?_, (g.safe (Nat.le_refl _) e).more (grow k)⟩
    · rw [g.termAt (by omega)]; exact c'
    · rw [g.take b, g.take (by omega)]; exact d
  case ack =>
    rw [acks, term, won]
    intro k v n h
    obtain ⟨a, b, c'⟩ := inv.ack k v n h
    exact ⟨a, Nat.le_trans b (grow k).length_le, c'⟩
  case keepLog =>
    rw [acks]
    intro k v n m h hm own
    rw [g.termAt (inv.place h hm)] at own
    exact (g.has (inv.place h hm) (inv.keepLog k v n m h hm own)).more (more v)
  case keepBallot =>
    rw [acks, grants, ballot]
    intro k k' v d n m hg lt h hm own
    rw [g.termAt (inv.place h hm)] at own
    exact g.has (inv.place h hm) (inv.keepBallot k k' v d n m hg lt h hm own)
  case keepBook =>
    rw [won]
    intro k k' m hk hk' lt len own
    by_cases short : m ≤ (s.book k).length
    · rw [g.termAt short] at own
      exact (g.has short (inv.keepBook k k' m hk hk' lt short own)).more (grow k')
    · -- The new entry of an old leader: a quorum is in a later term, and nobody acknowledged it.
      have : k = s.term c := by
        apply Classical.byContradiction
        intro e; rw [book k e] at len; exact short len
      subst this
      cases hw : s.won k' with
      | none => exact absurd hw hk'
      | some d =>
        obtain ⟨q, hq, votes⟩ := inv.wonQuorum k' d hw
        refine .inl ⟨q, hq, fun v hv => ⟨?_, fun n hn => ?_⟩⟩
        · rw [term]; have := (inv.grantTerm k' v d (votes v hv)).1; omega
        · rw [acks] at hn; have := (inv.ack _ v n hn).2.1; omega
  case commit =>
    rw [commit, term]
    exact fun v => (g.safe (Nat.le_refl _) (inv.commit v)).more (more v)

end Raft
