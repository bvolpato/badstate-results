import Raft.Inv
namespace Raft

theorem keepsRestart : KeepsRestart := by
  intro S _ Q s v n meet inv less
  exact { inv with
    cand := fun c hc => by
      simp only [put] at hc; split at hc
      · cases hc
      · exact inv.cand c hc
    lead := fun c hc => by
      simp only [put] at hc; split at hc
      · cases hc
      · exact inv.lead c hc
    commit := fun w => by
      simp only [put]; split
      · next e => subst e; exact (inv.commit w).less less
      · exact inv.commit w
    late := fun c i hc => by
      simp only [put] at hc; split at hc
      · cases hc
      · exact inv.late c i hc }

theorem keepsNewTerm : KeepsNewTerm := by
  intro S _ Q s v t meet inv lt
  have g : Grow s { s with term := put s.term v t, voted := put s.voted v none, role := put s.role v .follower } :=
    ⟨fun w => by simp only [put]; split <;> simp_all <;> omega, fun _ h => h, fun _ => List.prefix_refl _,
      fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
  have up := g.term
  exact { inv with
    grantTerm := fun k w c h => by
      have old := inv.grantTerm k w c h
      refine ⟨Nat.le_trans old.1 (up w), fun eq => ?_⟩
      simp only [put] at eq ⊢
      split at eq
      · next e => subst e; omega
      · next e => simp only [e, ite_false]; exact old.2 eq
    askTerm := fun k c i j h => Nat.le_trans (inv.askTerm k c i j h) (up c)
    cand := fun c hc => by
      simp only [put] at hc ⊢; split at hc
      · cases hc
      · next e => simp only [e, ite_false]; exact inv.cand c hc
    wonTerm := fun k c h => ⟨Nat.le_trans (inv.wonTerm k c h).1 (up c), (inv.wonTerm k c h).2⟩
    lead := fun c hc => by
      simp only [put] at hc ⊢; split at hc
      · cases hc
      · next e => simp only [e, ite_false]; exact inv.lead c hc
    late := fun c i hc lt' => by
      simp only [put] at hc; split at hc
      · cases hc
      · next e =>
        simp only [put, e, ite_false] at lt' ⊢
        obtain ⟨q, hq, hv⟩ := inv.late c i hc lt'
        exact ⟨q, hq, fun w hw => ⟨Nat.lt_of_lt_of_le (hv w hw).1 (up w), (hv w hw).2⟩⟩
    sent := fun k p j es m h => by
      obtain ⟨a, b, c, d, e⟩ := inv.sent k p j es m h
      exact ⟨a, b, c, d, g.safe (Nat.le_refl _) e⟩
    ack := fun k w n h => by
      obtain ⟨a, b, c⟩ := inv.ack k w n h
      exact ⟨Nat.le_trans a (up w), b, c⟩
    keepLog := fun k w n m h hm own => g.has (inv.place h hm) (inv.keepLog k w n m h hm own)
    keepBallot := fun k k' w c n m hg lt' h hm own =>
      g.has (inv.place h hm) (inv.keepBallot k k' w c n m hg lt' h hm own)
    keepBook := fun k k' m hk hk' lt' len own => g.has len (inv.keepBook k k' m hk hk' lt' len own)
    commit := fun w => g.safe (up w) (inv.commit w) }

theorem keepsSend : KeepsSend := by
  intro S _ Q s c p n meet inv hl hp
  exact { inv with
    sent := fun k p' j es m h => by
      rcases h with old | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact inv.sent k p' j es m old
      · obtain ⟨w, eq⟩ := inv.lead c hl
        rw [← eq]
        refine ⟨by simp only [w]; simp, ?_, rfl, ?_, ?_⟩
        · simp only [List.length_take, List.length_drop]; omega
        · have := List.take_append_drop p' (s.log c)
          rw [List.take_add]
          congr 1
          simp only [List.length_take, List.length_drop]
          rw [List.take_eq_take_iff]
          simp only [List.length_drop]; omega
        · exact inv.commit c }

theorem keepsAdvance : KeepsAdvance := by
  intro S _ Q s c m meet inv hl hm hs
  obtain ⟨w, eq⟩ := inv.lead c hl
  exact { inv with
    commit := fun v => by
      simp only [put]; split
      · next e =>
        subst e
        have hs' : Stored Q ownTerm s (s.term v) m := by rw [Stored, ← eq]; exact hs
        refine ⟨hs.2.2.1, .inr ⟨s.term v, m, Nat.le_refl _, by simp only [w]; simp, hs', ?_⟩⟩
        rw [eq]; exact List.prefix_refl _
      · exact inv.commit v }

theorem keepsSelf : KeepsSelf := by
  intro S _ Q s c meet inv hl
  obtain ⟨w, eq⟩ := inv.lead c hl
  have g : Grow s { s with acks := fun t v n => s.acks t v n ∨ (t = s.term c ∧ v = c ∧ n = (s.log c).length) } :=
    ⟨fun _ => Nat.le_refl _, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => .inl h,
      fun k v n h => by
        rcases h with old | ⟨rfl, rfl, rfl⟩
        · exact .inl old
        · exact .inr (Nat.le_refl _)⟩
  have whole : s.won (s.term c) ≠ none := by rw [w]; simp
  exact { inv with
    sent := fun k p j es m h => by
      obtain ⟨a, b, c, d, e⟩ := inv.sent k p j es m h
      exact ⟨a, b, c, d, g.safe (Nat.le_refl _) e⟩
    ack := fun k v n h => by
      rcases h with old | ⟨rfl, rfl, rfl⟩
      · exact inv.ack k v n old
      · exact ⟨Nat.le_refl _, by rw [eq]; exact Nat.le_refl _, whole⟩
    keepLog := fun k v n m h hm own => by
      rcases h with old | ⟨rfl, rfl, rfl⟩
      · exact g.has (inv.place old hm) (inv.keepLog k v n m old hm own)
      · right; show (s.book (s.term v)).take m <+: s.log v
        rw [eq]; exact List.take_prefix _ _
    keepBallot := fun k k' v d n m hg lt h hm own => by
      rcases h with old | ⟨rfl, rfl, rfl⟩
      · exact g.has (inv.place old hm) (inv.keepBallot k k' v d n m hg lt old hm own)
      · have := (inv.grantTerm k' v d hg).1; omega
    keepBook := fun k k' m hk hk' lt len own => g.has len (inv.keepBook k k' m hk hk' lt len own)
    commit := fun v => g.safe (Nat.le_refl _) (inv.commit v) }

end Raft
