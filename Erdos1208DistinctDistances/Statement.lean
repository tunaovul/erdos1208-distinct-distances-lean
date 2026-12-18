/-
`PairwiseDistinctDistances`, `Erdos1208.HasDistinctDistances`,
`Erdos1208.maxDistinctDistanceSubset`, `Erdos1208.F` and the statement of
`Erdos1208.erdos_1208.upper_bound` below are copied from google-deepmind/formal-conjectures,
commit d73607537dfd908c1958144d08991e4b885ad30b (Copyright 2025 and 2026 The Formal Conjectures
Authors, Apache License 2.0).
-/
import Mathlib

/-!
# The integer-grid upper bound for distinct-distance subsets (Erdős #1208): the statement

For `d ≥ 2` let `F d n` be the least `m` such that every set of `n` points in `ℝ^d` contains `m`
points with pairwise distinct distances. Erdős Problem #1208 asks for the order of growth of
`F d n` for fixed `d`; that question is open. The integer grid gives `F d n = O(n^{1/d})`, and
this is the statement here.

Source (verbatim): google-deepmind/formal-conjectures, commit
`d73607537dfd908c1958144d08991e4b885ad30b` (#4258, merged 2026-12-13), unchanged on `main` at
`747e8ae5135dcbcf00a1092f13b6eceac30f0358` (2026-12-17):

* `FormalConjecturesForMathlib/Geometry/Metric.lean`: `PairwiseDistinctDistances` (top level,
  under `variable {X : Type*} [MetricSpace X]`);
* `FormalConjectures/ErdosProblems/1208.lean`: `Erdos1208.HasDistinctDistances`,
  `Erdos1208.maxDistinctDistanceSubset`, `Erdos1208.F` and the theorem
  `Erdos1208.erdos_1208.upper_bound` (tagged `research solved`), whose statement is the body of
  `statement` below.

The formal-conjectures commit this project depends on, `54914c8e4fcb429392af49d784274db329ae9feb`,
predates both files, so the text is copied here, with the same names. Upstream files use the Lean
module system (`module`, `public import`, `@[expose] public section`); those keywords are
omitted here, which does not change the definitions. The theorem's binders
`(d : ℕ) (hd : 2 ≤ d)` become `∀ (d : ℕ) (hd : 2 ≤ d)`, the same type; the unused-variable
linter is switched off for that one declaration, since `hd` is not referenced.

Edge cases: `d = 0, 1` are excluded, as upstream. `F d n` is an `sInf` over a nonempty set of
naturals for every `n` (an `n`-point set exists in `ℝ^d` for `d ≥ 1`), so it is not a junk
value. `maxDistinctDistanceSubset P` is an `sSup` of a set of naturals that contains `0` and is
bounded by `P.card`. `=O[atTop]` ignores small `n`. `(1 : ℝ) / (d : ℝ)` is a real exponent
(`Real.rpow`).
-/

section

variable {X : Type*} [MetricSpace X]

/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs: whenever
`x, y, z, w ∈ A` with `x ≠ y`, `z ≠ w` and `dist x y = dist z w`, then `{x, y} = {z, w}`. -/
def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

end

open Filter
open scoped Asymptotics

namespace Erdos1208

/-- A finite set has distinct distances if equal distances between pairs of distinct points
determine the same unordered pair. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of $P$. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum, over all $n$-point sets in $\mathbb{R}^d$, of the largest cardinality of a
distinct-distance subset. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

end Erdos1208

namespace Erdos1208DistinctDistances

open Erdos1208

-- The binder name `hd` is kept from upstream, where it names a theorem hypothesis.
set_option linter.unusedVariables false in
/-- The statement of formal-conjectures' `Erdos1208.erdos_1208.upper_bound`: the integer grid
gives $F_d(n) \ll n^{1/d}$ for $d \geq 2$. -/
def statement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))

end Erdos1208DistinctDistances
