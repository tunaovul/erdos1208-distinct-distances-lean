# The integer-grid upper bound for distinct-distance subsets (Erdős #1208) in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos1208-distinct-distances-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos1208-distinct-distances-lean/actions/workflows/lean_action_ci.yml)

For $d \ge 2$, let $F_d(n)$ be the least $m$ such that every set of $n$ points in $\mathbb R^d$
contains $m$ points whose pairwise distances are all different. This repository contains a
complete Lean 4 / Mathlib proof that, for every fixed $d \ge 2$,

$$F_d(n) = O(n^{1/d}).$$

The statement is formal-conjectures' `Erdos1208.erdos_1208.upper_bound`, copied verbatim
together with its definitions. This is not the first Lean proof of that statement. An earlier one, together with the sharper
planar bound `upper_bound_plane`, is in [ChironTheCentaur/formal-conjectures-proofs](https://github.com/ChironTheCentaur/formal-conjectures-proofs/commit/0c2fc23ceae63de99f167479f068189a5230a8f4)
(commit of 14 December 2026, registered on Palomar as [PALOMAR-2026-12-18-000057](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000057&version=1)). I missed it in my search of
18 December 2026, and the proof here was written independently.

The mathematics is classical: the integer grid is the example (see
[The mathematics](#the-mathematics)). No new mathematics is claimed.

[Erdős problem #1208](https://www.erdosproblems.com/1208) asks for the order of growth of
$F_d(n)$ for fixed $d$. That question is open, and this repository does not address it.

## The theorem

```lean
open Filter
open scoped Asymptotics
open Erdos1208

def statement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))

theorem Erdos1208DistinctDistances.proof : Erdos1208DistinctDistances.statement
```

with these definitions:

```lean
variable {X : Type*} [MetricSpace X]

def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

namespace Erdos1208

def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

end Erdos1208
```

The body of `statement` is the statement of this theorem in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
file `FormalConjectures/ErdosProblems/1208.lean`:

```lean
@[category research solved, AMS 52]
theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  sorry
```

`HasDistinctDistances`, `maxDistinctDistanceSubset` and `F` come from the same file, and
`PairwiseDistinctDistances` from `FormalConjecturesForMathlib/Geometry/Metric.lean`, all at
commit
[`d736075`](https://github.com/google-deepmind/formal-conjectures/commit/d73607537dfd908c1958144d08991e4b885ad30b)
(#4258, merged 2026-12-13). These parts are unchanged on `main` at `747e8ae5` (2026-12-17). This
project depends on formal-conjectures at the earlier commit
[`54914c8e`](https://github.com/google-deepmind/formal-conjectures/tree/54914c8e4fcb429392af49d784274db329ae9feb),
which predates both files, so the text is copied into
`Erdos1208DistinctDistances/Statement.lean` with the same names. Upstream uses the Lean module
system (`module`, `public import`, `@[expose] public section`); those keywords are left out,
which does not change the definitions.

Points to note:

- `F d n` is an `sInf` over a nonempty set of naturals, because $\mathbb R^d$ has $n$-point
  sets for every $n$, so it is not a junk value: an upper bound has to exhibit an actual
  $n$-point set. `maxDistinctDistanceSubset P` is an `sSup` of a set of naturals that contains
  0 and is bounded by `P.card`.
- `PairwiseDistinctDistances` compares pairs of distinct points: if $x \ne y$, $z \ne w$ and
  $|x - y| = |z - w|$, then $\lbrace x, y\rbrace  = \lbrace z, w\rbrace$.
- `=O[atTop]` (Mathlib's `Asymptotics.IsBigO`) ignores small $n$, and
  `(1 : ℝ) / (d : ℝ)` is a real exponent (`Real.rpow`). The cases $d = 0, 1$ are excluded, as
  upstream.

The proof gives an explicit constant: $F_d(n) \le 6d\thinspace n^{1/d}$ for all $n \ge 1$. No attempt
was made to optimise it.

## The mathematics

The bound comes from the integer grid, as noted on
[erdosproblems.com/1208](https://www.erdosproblems.com/1208) and in formal-conjectures'
docstring for the theorem. The proof (`Erdos1208DistinctDistances/Proof.lean`) runs as follows.

1. Let $m = \lceil n^{1/d} \rceil$, so that $m^d \ge n$ and, for $n \ge 1$,
   $m \le 2n^{1/d}$. Take any $n$ points $P$ of the grid $\lbrace 0, \dots, m-1\rbrace^d$ (`pt`,
   `pt_injective`).
2. The squared distance between two grid points is a sum of $d$ squares of integers of absolute
   value less than $m$, so it is a natural number at most $dm^2$ (`pt_dist`).
3. Let $S \subseteq P$ have pairwise distinct distances. On ordered pairs of distinct points of
   $S$, the map $(x, y) \mapsto |x - y|^2$ is at most 2-to-1, since only $(x, y)$ and $(y, x)$
   can share a value, and it takes at most $dm^2 + 1$ values. So
   $|S|(|S| - 1) \le 2(dm^2 + 1)$ (`card_bound`).
4. Hence $|S| \le 3dm$, so $F_d(n) \le$ `maxDistinctDistanceSubset P` $\le 3dm \le 6d\thinspace n^{1/d}$
   (`F_le` and `proof`).

## Related work

- [cadamcat/distinct-distances-lean4](https://github.com/cadamcat/distinct-distances-lean4)
  (Apache-2.0) formalizes the higher-dimensional distinct-distances theorem, including an
  integer-grid construction of $n$ points in $\mathbb R^d$ with $O(n^{2/d})$ distinct
  distances. Together with a counting step like `card_bound`, that construction also gives the
  statement here. Its code was not used: the proof in this repository was written
  independently.
- [rjwalters/lean-genius](https://github.com/rjwalters/lean-genius),
  `proofs/Proofs/Erdos1208Problem.lean`, treats the planar case $d = 2$: it proves a counting
  lemma for distinct-distance sets and states the upper and lower bounds for $F_2(n)$ as axioms.

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean v4.33.1 and depends
on formal-conjectures at commit `54914c8e`, which brings in Mathlib. No file of
formal-conjectures is imported, since that commit predates `1208.lean`; the dependency fixes the
Mathlib version the proof was checked against.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the axioms of the proof:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

CI runs the same steps and fails unless the list of axioms is exactly these three.

A port to Lean v4.35.0 and Mathlib alone, in the layout of the
[Palomar registry](https://palomar-registry.org/), is in
[erdos1208-distinct-distances-palomar](https://github.com/tunaovul/erdos1208-distinct-distances-palomar).

Layout: `Erdos1208DistinctDistances/Statement.lean` (the definitions and the statement) and
`Erdos1208DistinctDistances/Proof.lean` (the proof, 141 lines).

## How it was made

The Lean proof was written by Claude (Anthropic), working from the statement alone; I chose the
target and approved the statement before any proving, and the proof was checked by Lean's
kernel.

## Credits

- P. Erdős, for the problem, and the contributors to erdosproblems.com, for the record of the
  grid bound.
- [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
  for the statement and the definitions (#4258), and Mathlib, for everything else.

## References

- P. Erdős, *Néhány geometriai problémáról* (On some geometrical problems, in Hungarian), Mat.
  Lapok 8 (1957), 86–92.
- P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980),
  89–115.
- [Erdős problem #1208](https://www.erdosproblems.com/1208)

## License

Apache-2.0 (`LICENSE`). The definitions and the statement are copied from formal-conjectures
(Apache-2.0, copyright The Formal Conjectures Authors).
