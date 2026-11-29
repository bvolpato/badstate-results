# Binary search and merge sort, proved and explained

Lean proofs for every array and every list, split into statements that machines check in any order, next to the 32-bit fault that stayed in the Java library for about nine years.

## What it means

A small example that shows each part of a claim, from the sentence to the kernels that check its proof.

## What we learned

The easy half of a correct sort is the order. The controls prove that each half of the statement is needed.

## Evidence

| Claim | Verdict | Check | Strength | About | Hosts |
| --- | --- | --- | --- | --- | --- |
| binary-search/BS-001 | holds | Lean proof for every array | proved | model | 3 |
| binary-search/BS-002 | holds | Lean proof of the read count | proved | model | 3 |
| binary-search/BS-003 | holds | Z3 over all windows, about 2^61 | proved | model | 5 |
| binary-search/BS-004 | refuted | Z3 looks for a window that breaks it | proved | model | 5 |
| sorting/SO-001 | holds | Lean proof for every list | proved | model | 3 |
| sorting/SO-002 | holds | Every array in the bounds | bounded | code | 4 |
| sorting/SO-003 | holds | Lean proof for every list | proved | model | 3 |

### Binary search is correct

> For every array in order and every value x, the search returns an index that holds x if x is in the array, and returns nothing if x is not in the array.

Verdict: **holds**.

- The search keeps a window and halves it. The proof has one idea: an element that leaves the window cannot be x.
- The middle is always inside the window, so each step makes the window smaller and the search ends.
- If the search returns an index, that index holds x. This part does not need the array to be in order.
- If the search returns nothing, x is not in the array. This part needs the order, and a control proves that: the array [3, 1, 2] hides its 3.
- A second control proves that the statement is sharp: a search that moves `hi` one step too far loses an element.

**Lean proof for every array** (lean).

- Bounds: None. The proof covers every array of integers and every value.
- Assumes: Indexes are natural numbers without a limit. BS-003 covers machine integers.
- Assumes: The program is a Lean function. It is not the source of a library.

Files: [systems/binary-search](../../../systems/binary-search)

### Binary search reads few elements

> A search of n elements reads at most log2(n) + 1 of them.

Verdict: **holds**.

- A window with fewer than 2^k elements needs at most k reads, because each read halves it.
- The control shows that the bound can fail: a search from left to right needs four reads for four elements, and the bound allows three.

**Lean proof of the read count** (lean).

- Bounds: None. The proof covers every array of integers and every value.
- Assumes: The function `reads` counts the probes of the loop. Each probe counts as one read.

Files: [systems/binary-search](../../../systems/binary-search)

### The safe midpoint stays in the window

> For 32-bit signed integers with 0 <= lo < hi, the value lo + (hi - lo) / 2 is at least lo and less than hi.

Verdict: **holds**.

- Z3 looked for any pair of 32-bit integers that puts `lo + (hi - lo) / 2` outside the window. There is none.
- The same query with `(lo + hi) / 2` finds a counterexample, so the query can see the fault.

**Z3 over all windows, about 2^61** (smt).

- Bounds: 32-bit signed integers, every pair with 0 <= lo < hi.

Files: [systems/binary-search](../../../systems/binary-search)

### The classic midpoint stays in the window

> For 32-bit signed integers with 0 <= lo < hi, the value (lo + hi) / 2 is at least lo and less than hi.

Verdict: **refuted**. This sentence is false.

- This sentence sounds obvious and is false. The sum `lo + hi` can exceed the largest 32-bit integer and become negative.
- Java had this fault in its library for about nine years. It needs an array with more than a billion elements, so tests did not find it.
- This is the kind of fault that badstate looks for: an assumption that nobody wrote down, which holds in every small test.

**Z3 looks for a window that breaks it** (smt).

- Bounds: 32-bit signed integers, every pair with 0 <= lo < hi.
- Assumes: 32-bit addition wraps around on overflow, as in Java and in Go.

```json
{
 "hi": "2065184832",
 "lo": "2033480640",
 "mid": "-98150912"
}
```

Files: [systems/binary-search](../../../systems/binary-search)

### Merge sort is correct

> For every list of integers, the output of the sort is in order and is a permutation of the input.

Verdict: **holds**.

- The output must be in order and must be a permutation of the input. The proof handles the two halves separately.
- Both halves rest on facts about one merge step.
- The control shows why the second half matters. A merge that drops one of two equal elements still gives a list in order.

**Lean proof for every list** (lean).

- Bounds: None. The proof covers every list of integers.
- Assumes: The program is a Lean function on lists. SO-002 checks an array program in Python.

Files: [systems/sorting](../../../systems/sorting)

### The array merge sort is correct and stable

> For every array of up to 7 elements with 3 different keys, the Python program returns the keys in order, keeps every element, and keeps the original order of elements with equal keys.

Verdict: **holds**.

- The Lean proof is about lists. This check runs a real program with indexes and a shared buffer on all 3,280 small arrays.
- It also checks stability: equal keys keep their order. A merge that prefers the right side fails on the array [0, 0].
- A merge that stops too early fails on the array [1, 0].

**Every array in the bounds** (python).

- Bounds: All arrays of 0 to 7 elements with keys 0, 1, and 2. That is 3,280 arrays.

Files: [systems/sorting](../../../systems/sorting)

### There is only one correct answer

> If two lists are both in order and both are permutations of one input, they are the same list.

Verdict: **holds**.

- Any two lists that are in order and are permutations of one input are the same list.
- Both conditions are needed. Two controls prove that each one alone allows two answers.
- This makes comparison tests safe: a fast sort is correct exactly when it equals a slow correct sort.

**Lean proof for every list** (lean).

- Bounds: None. The proof covers every list of integers.

Files: [systems/sorting](../../../systems/sorting)

## Limits

The proofs are about Lean functions. The sort also runs as a Python program on small arrays.

## Earlier work

Known. Both proofs are classic exercises.

## Check it yourself

Each script has the exact inputs and commands of one recorded run. It needs only the tools in [TOOLS.md](../../../rerun/TOOLS.md).

- [BS-001, Lean proof for every array](../../../rerun/binary-search/BS-001-lean)
- [BS-002, Lean proof of the read count](../../../rerun/binary-search/BS-002-lean)
- [BS-003, Z3 over all windows, about 2^61](../../../rerun/binary-search/BS-003-z3)
- [BS-004, Z3 looks for a window that breaks it](../../../rerun/binary-search/BS-004-z3)
- [SO-001, Lean proof for every list](../../../rerun/sorting/SO-001-lean)
- [SO-002, Every array in the bounds](../../../rerun/sorting/SO-002-exhaustive)
- [SO-003, Lean proof for every list](../../../rerun/sorting/SO-003-lean)

Evidence digest: `5fdac95f389a180568db95e71b8f73b143e01b72ef49acd97828e02c67117375`
