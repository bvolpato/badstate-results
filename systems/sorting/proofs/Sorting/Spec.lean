/-!
# Sorting: the program and what "correct" means

A sort is correct if the output is in order and is a permutation of the input. The second half is
easy to forget. A program that returns an empty list is always "in order".
-/
namespace Sorting

/-- The list is in order, smallest first. -/
def InOrder (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

/-- Merge two lists. -/
def merge : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys

/-- Sort: split in half, sort each half, and merge. -/
def sort (xs : List Int) : List Int :=
  if xs.length ≤ 1 then xs
  else merge (sort (xs.take (xs.length / 2))) (sort (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ## Statements -/

/-- A merge keeps every element of both inputs, and adds none. -/
def MergeKeepsAll : Prop := ∀ xs ys : List Int, (merge xs ys).Perm (xs ++ ys)

/-- A merge of two lists in order is in order. -/
def MergeKeepsOrder : Prop :=
  ∀ xs ys : List Int, InOrder xs → InOrder ys → InOrder (merge xs ys)

/-- The output is a permutation of the input. -/
def SortKeepsAll : Prop := ∀ xs : List Int, (sort xs).Perm xs

/-- The output is in order. -/
def SortOrders : Prop := ∀ xs : List Int, InOrder (sort xs)

/-- The main statement: the output is in order, and it is a permutation of the input. -/
def Correct : Prop := ∀ xs : List Int, InOrder (sort xs) ∧ (sort xs).Perm xs

/-- There is only one correct answer. Any other correct sort returns the same list. -/
def AnswerIsUnique : Prop :=
  ∀ xs ys zs : List Int, InOrder ys → InOrder zs → ys.Perm xs → zs.Perm xs → ys = zs

/-! ## Controls -/

/-- A wrong merge: it drops one of two equal elements. -/
def badMerge : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: badMerge xs (y :: ys)
    else if y < x then y :: badMerge (x :: xs) ys
    else x :: badMerge xs ys

/-- Order alone does not catch the wrong merge on this input, but the permutation does. -/
def DuplicatesAreCaught : Prop :=
  ∃ xs ys : List Int, InOrder xs ∧ InOrder ys ∧ InOrder (badMerge xs ys) ∧
    ¬ (badMerge xs ys).Perm (xs ++ ys)

/-- `MergeKeepsOrder` needs its inputs to be in order. -/
def OrderIsNeeded : Prop := ¬ ∀ xs ys : List Int, InOrder (merge xs ys)

/-- `AnswerIsUnique` needs both lists to be permutations of one input. -/
def OneInputIsNeeded : Prop :=
  ¬ ∀ ys zs : List Int, InOrder ys → InOrder zs → ys = zs

/-- `AnswerIsUnique` needs both lists to be in order. -/
def BothOrdersAreNeeded : Prop :=
  ¬ ∀ xs ys zs : List Int, InOrder ys → ys.Perm xs → zs.Perm xs → ys = zs

end Sorting
