import Raft.Inv
namespace Raft

theorem keepsTimeout : KeepsTimeout := by
  intro S _ Q s c meet inv
  generalize hs : ({ s with
      term := put s.term c (s.term c + 1), voted := put s.voted c (some c), role := put s.role c .candidate,
      asks := fun t d i k => s.asks t d i k ∨
        (t = s.term c + 1 ∧ d = c ∧ i = (s.log c).length ∧ k = lastTerm (s.log c)),
      grants := fun t v d => s.grants t v d ∨ (t = s.term c + 1 ∧ v = c ∧ d = c),
      ballot := fun t v => if t = s.term c + 1 ∧ v = c then s.log c else s.ballot t v } : State S) = u
  have up : ∀ w, s.term w ≤ u.term w := by
    intro w; subst hs; simp only [put]; split
    · next e => subst e; omega
    · exact Nat.le_refl _
  have self : u.term c = s.term c + 1 := by subst hs; simp [put]
  have other : ∀ w, w ≠ c → u.term w = s.term w := by intro w h; subst hs; simp [put, h]
  have g : Grow s u := by
    refine ⟨up, ?_, ?_, ?_, ?_⟩ <;> subst hs
    · exact fun _ h => h
    · exact fun _ => List.prefix_refl _
    · exact fun _ _ _ h => h
    · exact fun _ _ _ h => .inl h
  have old : ∀ k d, s.grants k c d → k ≠ s.term c + 1 := fun k d h => by
    have := (inv.grantTerm k c d h).1; omega
  have ballot : ∀ k v, ¬ (k = s.term c + 1 ∧ v = c) → u.ballot k v = s.ballot k v := by
    intro k v h; subst hs; simp only [h, ite_false]
  have mine : u.ballot (s.term c + 1) c = s.log c := by subst hs; simp
  have asks : ∀ k d i j, u.asks k d i j ↔ s.asks k d i j ∨
      (k = s.term c + 1 ∧ d = c ∧ i = (s.log c).length ∧ j = lastTerm (s.log c)) := by
    intro k d i j; subst hs; exact Iff.rfl
  have grants : ∀ k v d, u.grants k v d ↔ s.grants k v d ∨ (k = s.term c + 1 ∧ v = c ∧ d = c) := by
    intro k v d; subst hs; exact Iff.rfl
  have log : u.log = s.log := by subst hs; rfl
  have book : u.book = s.book := by subst hs; rfl
  have won : u.won = s.won := by subst hs; rfl
  have acks : u.acks = s.acks := by subst hs; rfl
  have sent : u.sent = s.sent := by subst hs; rfl
  have commit : u.commit = s.commit := by subst hs; rfl
  have votedC : u.voted c = some c := by subst hs; simp [put]
  have voted : ∀ w, w ≠ c → u.voted w = s.voted w := by intro w h; subst hs; simp [put, h]
  have roleC : u.role c = .candidate := by subst hs; simp [put]
  have role : ∀ w, w ≠ c → u.role w = s.role w := by intro w h; subst hs; simp [put, h]
  clear hs
  have notWon : s.won (s.term c + 1) ≠ some c := fun h => by
    have := (inv.wonTerm _ c h).1; omega
  constructor
  case grantTerm =>
    intro k v d h
    rcases (grants k v d).1 h with h | ⟨rfl, rfl, rfl⟩
    · have old := inv.grantTerm k v d h
      refine ⟨Nat.le_trans old.1 (up v), fun eq => ?_⟩
      by_cases e : v = c
      · subst e; omega
      · rw [voted v e]; rw [other v e] at eq; exact old.2 eq
    · exact ⟨by omega, fun _ => votedC⟩
  case grantOne =>
    intro k v d d' h h'
    rcases (grants k v d).1 h with h | ⟨rfl, rfl, rfl⟩ <;> rcases (grants _ _ d').1 h' with h' | ⟨e, e', e''⟩
    · exact inv.grantOne k v d d' h h'
    · subst e'; exact absurd e (old k d h)
    · exact absurd rfl (old _ d' h')
    · exact e''.symm
  case grantAsk =>
    intro k v d h
    rcases (grants k v d).1 h with h | ⟨rfl, rfl, rfl⟩
    · obtain ⟨i, j, a, b⟩ := inv.grantAsk k v d h
      refine ⟨i, j, (asks ..).2 (.inl a), ?_⟩
      rw [ballot k v (fun e => old k d (e.2 ▸ h) e.1)]
      exact b
    · exact ⟨_, _, (asks ..).2 (.inr ⟨rfl, rfl, rfl, rfl⟩), by rw [mine]; exact .inr ⟨rfl, Nat.le_refl _⟩⟩
  case askTerm =>
    intro k d i j h
    rcases (asks k d i j).1 h with h | ⟨rfl, rfl, _, _⟩
    · exact Nat.le_trans (inv.askTerm k d i j h) (up d)
    · omega
  case askOne =>
    intro k d i j i' j' h h'
    rcases (asks k d i j).1 h with h | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases (asks _ _ i' j').1 h' with h' | ⟨e, e', e1, e2⟩
    · exact inv.askOne k d i j i' j' h h'
    · subst e'; have := inv.askTerm k d i j h; omega
    · have := inv.askTerm _ _ i' j' h'; omega
    · exact ⟨e1.symm, e2.symm⟩
  case cand =>
    intro d hd
    rw [log, won]
    by_cases e : d = c
    · subst e; rw [self]
      exact ⟨(asks ..).2 (.inr ⟨rfl, rfl, rfl, rfl⟩), notWon, by omega⟩
    · rw [other d e]; rw [role d e] at hd
      obtain ⟨a, b, l⟩ := inv.cand d hd
      exact ⟨(asks ..).2 (.inl a), b, l⟩
  case wonQuorum =>
    intro k d h; rw [won] at h
    obtain ⟨q, hq, hv⟩ := inv.wonQuorum k d h
    exact ⟨q, hq, fun v hm => (grants ..).2 (.inl (hv v hm))⟩
  case wonTerm =>
    intro k d h; rw [won] at h
    exact ⟨Nat.le_trans (inv.wonTerm k d h).1 (up d), (inv.wonTerm k d h).2⟩
  case bookNone => rw [won, book]; exact inv.bookNone
  case lead =>
    intro d hd
    rw [log, won, book]
    by_cases e : d = c
    · subst e; rw [roleC] at hd; cases hd
    · rw [other d e]; rw [role d e] at hd; exact inv.lead d hd
  case goodLog => rw [log]; exact fun v => g.good (inv.goodLog v)
  case goodBallot =>
    intro k v
    by_cases e : k = s.term c + 1 ∧ v = c
    · obtain ⟨rfl, rfl⟩ := e; rw [mine]; exact g.good (inv.goodLog _)
    · rw [ballot k v e]
      exact g.good (inv.goodBallot k v)
  case goodBook => rw [book]; exact fun k => g.good (inv.goodBook k)
  case monoLog => rw [log]; exact inv.monoLog
  case monoBallot =>
    intro k v
    by_cases e : k = s.term c + 1 ∧ v = c
    · obtain ⟨rfl, rfl⟩ := e; rw [mine]; exact inv.monoLog _
    · rw [ballot k v e]
      exact inv.monoBallot k v
  case monoBook => rw [book]; exact inv.monoBook
  case late =>
    intro d i hd lt
    rw [log] at lt
    by_cases e : d = c
    · -- An entry of a later term has a leader, and the voters of that leader are in its term.
      subst e; rw [self] at lt ⊢
      cases i with
      | zero => simp only [termAt] at lt; omega
      | succ i =>
        by_cases len : i < (s.log d).length
        · cases h : s.won (termAt (s.log d) (i + 1)) with
          | none => exact absurd h (inv.goodLog d i len).2
          | some w =>
            obtain ⟨q, hq, hv⟩ := inv.wonQuorum _ w h
            refine ⟨q, hq, fun v hm => ?_⟩
            have far := (inv.grantTerm _ v w (hv v hm)).1
            refine ⟨Nat.lt_of_lt_of_le lt (Nat.le_trans far (up v)), fun g' => ?_⟩
            rcases (grants _ v d).1 g' with g' | ⟨_, rfl, _⟩
            · obtain ⟨x, y, a, _⟩ := inv.grantAsk _ v d g'
              have := inv.askTerm _ d x y a; omega
            · omega
        · rw [termAt_big _ _ (by omega)] at lt; omega
    · rw [role d e] at hd; rw [other d e] at lt ⊢
      obtain ⟨q, hq, hv⟩ := inv.late d i hd lt
      refine ⟨q, hq, fun v hm => ⟨Nat.lt_of_lt_of_le (hv v hm).1 (up v), fun g' => ?_⟩⟩
      rcases (grants _ v d).1 g' with g' | ⟨_, _, h⟩
      · exact (hv v hm).2 g'
      · exact e h
  case termBook => rw [book]; exact inv.termBook
  case sent =>
    rw [sent, won, book]
    intro k p j es m h
    obtain ⟨a, b, c, d, e⟩ := inv.sent k p j es m h
    exact ⟨a, b, c, d, g.safe (Nat.le_refl _) e⟩
  case ack =>
    rw [acks, won, book]
    intro k v n h
    obtain ⟨a, b, c⟩ := inv.ack k v n h
    exact ⟨Nat.le_trans a (up v), b, c⟩
  case keepLog =>
    rw [acks, book, log]
    exact fun k v n m h hm own => g.has (inv.place h hm) (inv.keepLog k v n m h hm own)
  case keepBallot =>
    rw [acks, book]
    intro k k' v d n m hg lt h hm own
    rcases (grants k' v d).1 hg with hg | ⟨rfl, rfl, rfl⟩
    · rw [ballot k' v (fun e => old k' d (e.2 ▸ hg) e.1)]
      exact g.has (inv.place h hm) (inv.keepBallot k k' v d n m hg lt h hm own)
    · rw [mine]; exact g.has (inv.place h hm) (inv.keepLog k _ n m h hm own)
  case keepBook =>
    rw [won, book]
    exact fun k k' m hk hk' lt len own => g.has len (inv.keepBook k k' m hk hk' lt len own)
  case commit => rw [commit, log]; exact fun v => g.safe (up v) (inv.commit v)

end Raft
