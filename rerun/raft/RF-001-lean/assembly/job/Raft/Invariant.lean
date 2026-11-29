import Raft.Inv
namespace Raft

theorem invariant (timeout : KeepsTimeout) (vote : KeepsVote) (win : KeepsWin) (propose : KeepsPropose)
    (send : KeepsSend) (accept : KeepsAccept) (cut : KeepsCut) (early : KeepsEarly) (self : KeepsSelf) (advance : KeepsAdvance)
    (newTerm : KeepsNewTerm) (restart : KeepsRestart) : Invariant := by
  intro S _ Q s meet reach
  induction reach with
  | start =>
    have mono : Mono [] := fun i j le h => by
      simp only [List.length_nil, Nat.le_zero_eq] at h
      subst h; rw [Nat.le_zero.1 le]; exact Nat.le_refl _
    have good : Good (start S) [] := fun i h => by simp at h
    have zero : ∀ i, termAt ([] : Log) i = 0 := fun i => by cases i <;> simp [termAt]
    constructor <;> simp only [start] <;> first
      | exact fun _ => good
      | exact fun _ _ => good
      | exact fun _ => mono
      | exact fun _ _ => mono
      | (intros; rw [zero]; exact Nat.zero_le _)
      | exact fun _ => ⟨Nat.zero_le _, .inl rfl⟩
      | (intros; rfl)
      | (intros; contradiction)
      | (intros; simp_all)
  | step s t _ move inv =>
    cases move with
    | timeout c => exact timeout S Q s c meet inv
    | vote v c t i k a b d e => exact vote S Q s v c t i k meet inv a b d e
    | win c q a b d => exact win S Q s c q meet inv a b d
    | propose c x a => exact propose S Q s c x meet inv a
    | send c p n a b => exact send S Q s c p n meet inv a b
    | accept v t p k m all es l a a' b d e f => exact accept S Q s v t p k m all es l meet inv a a' b d e f
    | cut v t p k m d e es a b c f g h i j => exact cut S Q s v t p k m d e es meet inv a b c f g h i j
    | early v t p k m n es l a b c d e f => exact early S Q s v t p k m n es l meet inv a b c d e f
    | self c a => exact self S Q s c meet inv a
    | advance c m a b d => exact advance S Q s c m meet inv a b d
    | newTerm v t a => exact newTerm S Q s v t meet inv a
    | restart v n a => exact restart S Q s v n meet inv a

end Raft
