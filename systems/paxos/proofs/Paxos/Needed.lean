import Paxos.Spec
namespace Paxos

variable {A V : Type} [DecidableEq A] {Q : Quorums A}

/-- Every acceptor of a list can answer ballot `b`, if none of them knows a higher ballot. -/
theorem askAll (b : Nat) (l : List A) : ∀ s : State A V, Reach Q Allowed s → (∀ a, s.promise a ≤ b) →
    (∀ a, s.promise a = b → s.answer b a (s.vote a)) →
    ∃ t : State A V, Reach Q Allowed t ∧ t.vote = s.vote ∧ t.proposal = s.proposal ∧ t.voted = s.voted ∧
      (∀ a, t.promise a ≤ b) ∧ (∀ c d o, s.answer c d o → t.answer c d o) ∧ (∀ a, a ∈ l → t.answer b a (s.vote a)) := by
  induction l with
  | nil => exact fun s r low _ => ⟨s, r, rfl, rfl, rfl, low, fun _ _ _ h => h, fun a h => by cases h⟩
  | cons x l ih =>
    intro s r low done
    by_cases e : s.promise x = b
    · obtain ⟨t, rt, h1, h2, h3, h4, h5, h6⟩ := ih s r low done
      refine ⟨t, rt, h1, h2, h3, h4, h5, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h5 _ _ _ (done _ e)
      · exact h6 a ha
    · have lt : s.promise x < b := by have := low x; omega
      obtain ⟨t, rt, h1, h2, h3, h4, h5, h6⟩ := ih _ (.step _ _ r (.answer s b x lt))
        (fun a => by
          simp only [put]; split
          · exact Nat.le_refl _
          · exact low a)
        (fun a ha => by
          simp only [put] at ha
          split at ha
          · next e => exact .inr ⟨rfl, e, by rw [e]⟩
          · exact .inl (done a ha))
      refine ⟨t, rt, h1, h2, h3, h4, fun c d o h => h5 c d o (.inl h), fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h5 _ _ _ (.inr ⟨rfl, rfl, rfl⟩)
      · exact h6 a ha

/-- Every acceptor of a list can vote for a proposal, if none of them knows a higher ballot. -/
theorem acceptAll (b : Nat) (v : V) (l : List A) : ∀ s : State A V, Reach Q Allowed s → (∀ a, s.promise a ≤ b) →
    s.proposal b v →
    ∃ t : State A V, Reach Q Allowed t ∧ t.proposal = s.proposal ∧ (∀ a, t.promise a ≤ b) ∧
      (∀ c d w, s.voted c d w → t.voted c d w) ∧ (∀ a, a ∈ l → t.voted b a v) ∧ (∀ a, a ∉ l → t.vote a = s.vote a) := by
  induction l with
  | nil => exact fun s r low _ => ⟨s, r, rfl, low, fun _ _ _ h => h, fun a h => (by cases h), fun _ _ => rfl⟩
  | cons x l ih =>
    intro s r low prop
    obtain ⟨t, rt, h1, h2, h3, h4, h5⟩ := ih _ (.step _ _ r (.accept s b x v prop (low x)))
      (fun a => by
        simp only [put]; split
        · exact Nat.le_refl _
        · exact low a) prop
    refine ⟨t, rt, h1, h2, fun c d w h => h3 c d w (.inl h), fun a ha => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact h3 _ _ _ (.inr ⟨rfl, rfl, rfl⟩)
      · exact h4 a ha
    · rw [List.mem_cons, not_or] at ha
      rw [h5 a ha.2]
      simp [put, ha.1]

/-- A whole ballot, in which a quorum that did not vote answers, and another quorum votes. -/
theorem round (b : Nat) (p q : List A) (v : V) (s : State A V) (r : Reach Q Allowed s) (pos : 0 < b)
    (low : ∀ a, s.promise a < b) (fresh : ∀ w, ¬ s.proposal b w) (ask : Q.ask b p) (idle : ∀ a, a ∈ p → s.vote a = none) :
    ∃ t : State A V, Reach Q Allowed t ∧ (∀ a, t.promise a ≤ b) ∧ (∀ c d w, s.voted c d w → t.voted c d w) ∧
      (∀ a, a ∈ q → t.voted b a v) ∧ (∀ a, a ∉ q → t.vote a = s.vote a) ∧
      (∀ c w, t.proposal c w → s.proposal c w ∨ c = b) := by
  obtain ⟨t, rt, h1, h2, h3, h4, _, h6⟩ := askAll b p s r (fun a => Nat.le_of_lt (low a))
    (fun a e => absurd e (Nat.ne_of_lt (low a)))
  have pick : Allowed t b p v := ⟨s.vote, h6, .inl idle⟩
  obtain ⟨u, ru, k1, k2, k3, k4, k5⟩ := acceptAll b v q _
    (.step _ _ rt (.propose t b p v pos (by rw [h2]; exact fresh) ask pick)) h4 (.inr ⟨rfl, rfl⟩)
  refine ⟨u, ru, k2, fun c d w h => k3 c d w (by show t.voted c d w; rw [h3]; exact h), k4,
    fun a ha => by rw [k5 a ha]; show t.vote a = s.vote a; rw [h1], fun c w h => ?_⟩
  rw [k1] at h
  rcases h with h | ⟨e, _⟩
  · rw [h2] at h; exact .inl h
  · exact .inr e

theorem canChoose : CanChoose := by
  intro A V _ Q v usable
  obtain ⟨⟨p, ask⟩, ⟨q, tell⟩, _⟩ := usable 1 (by decide)
  obtain ⟨s, rs, _, _, h, _, _⟩ := round 1 p q v (start A V) .start (by decide) (fun _ => by simp [start])
    (fun _ h => h) ask (fun _ _ => rfl)
  exact ⟨s, rs, 1, q, by decide, tell, h⟩

theorem meetingIsNeeded : MeetingIsNeeded := by
  intro A V _ Q v w ne usable safe b c p q pos lt ask tell
  apply Classical.byContradiction
  intro apart
  have apart : ∀ a, a ∈ p → a ∉ q := fun a ap aq => apart ⟨a, ap, aq⟩
  obtain ⟨p0, ask0⟩ := (usable c pos).1
  obtain ⟨q1, tell1⟩ := (usable b (by omega)).2.1
  -- Ballot `c` chooses one value with the quorum `q`.
  obtain ⟨s, rs, low, _, votes, same, props⟩ := round c p0 q v (start A V) .start pos (fun _ => pos)
    (fun _ h => h) ask0 (fun _ _ => rfl)
  -- The quorum `p` did not see it, so ballot `b` chooses another value.
  obtain ⟨t, rt, _, keep, votes', _, _⟩ := round b p q1 w s rs (by omega) (fun a => Nat.lt_of_le_of_lt (low a) lt)
    (fun x h => by
      rcases props b x h with h | h
      · exact h
      · omega) ask (fun a ha => by rw [same a (apart a ha)]; rfl)
  exact ne (safe t v w rt ⟨c, q, pos, tell, fun a ha => keep _ _ _ (votes a ha)⟩ ⟨b, q1, by omega, tell1, votes'⟩)

theorem exact_ (enough : MeetingIsEnough) (needed : MeetingIsNeeded) : Exact := by
  intro A V _ Q v w ne usable
  exact ⟨needed A V Q v w ne usable, enough A V Q usable⟩

end Paxos
