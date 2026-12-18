import Erdos1208DistinctDistances.Statement

/-!
# The integer-grid upper bound for distinct-distance subsets (Erdős #1208): the proof

Take `n` points of the grid `{0,…,m-1}^d` with `m = ⌈n^{1/d}⌉`. Their squared distances are
naturals `≤ d m²`, and the ordered pairs of a distinct-distance subset map at most 2-to-1 to
distances. This gives `F d n ≤ 3 d m ≤ 6 d n^{1/d}` for `n ≥ 1`.
-/

open Filter
open scoped Asymptotics

namespace Erdos1208DistinctDistances

open Erdos1208

/-- Counting: a distinct-distance set whose squared distances are naturals `≤ B`. -/
theorem card_bound {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : HasDistinctDistances S)
    (B : ℕ) (hB : ∀ x ∈ S, ∀ y ∈ S, ∃ N : ℕ, N ≤ B ∧ dist x y ^ 2 = (N : ℝ)) :
    S.card * S.card - S.card ≤ 2 * (B + 1) := by
  classical
  rw [← Finset.offDiag_card]
  set f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p => dist p.1 p.2 ^ 2
  have himg : S.offDiag.image f ⊆ (Finset.range (B + 1)).image (fun N : ℕ => (N : ℝ)) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    rw [Finset.mem_offDiag] at hp
    obtain ⟨N, hN, h⟩ := hB p.1 hp.1 p.2 hp.2.1
    exact Finset.mem_image.2 ⟨N, Finset.mem_range.2 (by omega), h.symm⟩
  have hfib : ∀ a ∈ S.offDiag.image f, (S.offDiag.filter fun x => f x = a).card ≤ 2 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_offDiag] at hp
    have hsub : (S.offDiag.filter fun x => f x = f p) ⊆ {p, p.swap} := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_offDiag] at hq
      obtain ⟨⟨hq1, hq2, hq3⟩, hq4⟩ := hq
      have hd : dist q.1 q.2 = dist p.1 p.2 := by
        have := hq4
        simp only [f] at this
        exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
      rcases hS q.1 (by exact_mod_cast hq1) q.2 (by exact_mod_cast hq2) p.1
        (by exact_mod_cast hp.1) p.2 (by exact_mod_cast hp.2.1) hq3 hp.2.2 hd with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        left; exact Prod.ext h.1 h.2
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right; exact Prod.ext h.1 h.2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc S.offDiag.card ≤ 2 * (S.offDiag.image f).card := Finset.card_le_mul_card_image _ _ hfib
    _ ≤ 2 * ((Finset.range (B + 1)).image (fun N : ℕ => (N : ℝ))).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card himg)
    _ ≤ 2 * (B + 1) := by
        refine Nat.mul_le_mul_left _ (Finset.card_image_le.trans ?_)
        simp

/-- Grid point. -/
noncomputable def pt {d : ℕ} (m : ℕ) (f : Fin d → Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => ((f i : ℕ) : ℝ))

theorem pt_injective {d : ℕ} (m : ℕ) : Function.Injective (pt (d := d) m) := by
  intro f g h
  funext i
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) h
  simp only [pt] at this
  exact Fin.ext (by exact_mod_cast this)

theorem pt_dist {d : ℕ} (m : ℕ) (f g : Fin d → Fin m) :
    ∃ N : ℕ, N ≤ d * m ^ 2 ∧ dist (pt m f) (pt m g) ^ 2 = (N : ℝ) := by
  refine ⟨∑ i, (((f i : ℕ) : ℤ) - (g i : ℕ)).natAbs ^ 2, ?_, ?_⟩
  · calc ∑ i, (((f i : ℕ) : ℤ) - (g i : ℕ)).natAbs ^ 2 ≤ ∑ _i : Fin d, m ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left ?_ 2
          have := (f i).2; have := (g i).2; omega
      _ = d * m ^ 2 := by simp
  · rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pt]
    rw [← Int.cast_natCast (n := (((f i : ℕ) : ℤ) - (g i : ℕ)).natAbs), Int.natCast_natAbs,
      Int.cast_abs, sq_abs, Real.dist_eq, sq_abs]
    push_cast; ring

/-- Natural-number core: `F d n ≤ 3 d m` whenever `n ≤ m ^ d`, `1 ≤ m`, `1 ≤ d`. -/
theorem F_le {d n m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : n ≤ m ^ d) : F d n ≤ 3 * d * m := by
  classical
  let G : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (pt (d := d) m)
  have hG : G.card = m ^ d := by
    rw [Finset.card_image_of_injective _ (pt_injective m)]; simp
  obtain ⟨P, hPG, hP⟩ := Finset.exists_subset_card_eq (s := G) (n := n) (by omega)
  have h1 : F d n ≤ maxDistinctDistanceSubset P := Nat.sInf_le ⟨P, hP, rfl⟩
  refine h1.trans ?_
  refine csSup_le ⟨0, ∅, by simp, ?_, by simp⟩ ?_
  · intro x hx; simp at hx
  rintro k ⟨S, hSP, hS, rfl⟩
  have hB : ∀ x ∈ S, ∀ y ∈ S, ∃ N : ℕ, N ≤ d * m ^ 2 ∧ dist x y ^ 2 = (N : ℝ) := by
    intro x hx y hy
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 (hPG (hSP hx))
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (hPG (hSP hy))
    exact pt_dist m f g
  have hc := card_bound S hS _ hB
  by_contra hlt
  rw [not_le] at hlt
  set k := S.card
  have hdm : 1 ≤ d * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : (3 * d * m + 1) * (3 * d * m) ≤ k * k - k := by
    have : (3 * d * m + 1) * (3 * d * m) ≤ k * (k - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rwa [Nat.mul_sub, Nat.mul_one] at this
  have h3 : d * m ^ 2 ≤ (d * m) * (d * m) := by nlinarith
  nlinarith

theorem proof : statement := by
  intro d hd
  refine Asymptotics.IsBigO.of_bound (6 * d) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hr1 : 1 ≤ r := Real.one_le_rpow hn1 (by positivity)
  set m := ⌈r⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hrm : r ≤ m := Nat.le_ceil r
  have hmr : (m : ℝ) ≤ 2 * r := by
    have := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r)).le
    linarith
  have hnm : n ≤ m ^ d := by
    have : (n : ℝ) ≤ (m : ℝ) ^ d := by
      calc (n : ℝ) = r ^ d := by
            simp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            rw [one_div, inv_mul_cancel₀ hdpos.ne', Real.rpow_one]
        _ ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by linarith) hrm d
    exact_mod_cast this
  have hF := F_le (by omega : 1 ≤ d) hm1 hnm
  have hF' : (F d n : ℝ) ≤ 3 * d * m := by exact_mod_cast hF
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  calc (F d n : ℝ) ≤ 3 * d * m := hF'
    _ ≤ 3 * d * (2 * r) := by gcongr
    _ = 6 * d * r := by ring

end Erdos1208DistinctDistances
