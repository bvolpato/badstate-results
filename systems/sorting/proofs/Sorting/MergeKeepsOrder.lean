import Sorting.Spec
namespace Sorting

theorem mergeKeepsOrder (keeps : MergeKeepsAll) : MergeKeepsOrder := by
  intro xs ys
  fun_induction merge xs ys with
  | case1 ys => exact fun _ h => h
  | case2 xs _ => exact fun h _ => h
  | case3 x xs y ys le ih =>
    intro hx hy
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    refine List.pairwise_cons.mpr ⟨?_, ih hx'.2 hy⟩
    intro z mem
    -- z comes from xs or from y :: ys.
    have mem := (keeps xs (y :: ys)).mem_iff.mp mem
    rcases List.mem_append.mp mem with h | h
    · exact hx'.1 z h
    · rcases List.mem_cons.mp h with rfl | h
      · exact le
      · exact Int.le_trans le (hy'.1 z h)
  | case4 x xs y ys gt ih =>
    intro hx hy
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    refine List.pairwise_cons.mpr ⟨?_, ih hx hy'.2⟩
    intro z mem
    have mem := (keeps (x :: xs) ys).mem_iff.mp mem
    rcases List.mem_append.mp mem with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := hx'.1 z h
        omega
    · exact hy'.1 z h

end Sorting
