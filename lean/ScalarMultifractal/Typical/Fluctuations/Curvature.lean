module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ScalarMultifractal.Typical.Height.SampledLaw
import ScalarMultifractal.Curvature.LogPartition

/-! # The curvature of the partition function at one (Proposition 10.11, Step 5)

Source: `sections/10b-heights.tex:147`. For a probability `w` on finitely many cells the second
derivative at `q = 1` of `n^{-1} log_3 ∑_Q w_Q^q` is `(n log 3)^{-1}` times the variance of `log w`
under `w`; for the normalized masses the variance of `log w` is the variance of the logarithm of the
density. -/

public section

open Homogenization Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The second derivative at one of the partition function of a probability on finitely many
cells. -/
theorem iteratedDeriv_two_partition {I : Set (Fin d → ℤ)} [Fintype I] {w : I → ℝ}
    (h0 : ∀ y, 0 ≤ w y) (h1 : ∑ y, w y = 1) (a : ℝ) :
    iteratedDeriv 2 (fun q : ℝ ↦ a⁻¹ * Real.logb 3 (∑ᶠ y, w y ^ q)) 1 =
      (a * Real.log 3)⁻¹ * (∑ y, w y * Real.log (w y) ^ 2 - (∑ y, w y * Real.log (w y)) ^ 2) := by
  classical
  let e (y : I) : Set (Vec d) := {fun i ↦ ((y.1 i : ℤ) : ℝ)}
  have he : Function.Injective e := fun y y' h ↦ by
    have h2 := Set.singleton_injective h
    exact Subtype.ext (funext fun i ↦ by exact_mod_cast congrFun h2 i)
  let P : Set (Vec d) → ℝ≥0∞ := Function.extend e (fun y ↦ ENNReal.ofReal (w y)) 0
  have hP (y : I) : P (e y) = ENNReal.ofReal (w y) := he.extend_apply _ _ _
  let 𝒬 : Finset (Set (Vec d)) := Finset.univ.image e
  have hle (y : I) : w y ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (fun y _ ↦ h0 y) (Finset.mem_univ y)
  have hpos : ∃ y, 0 < w y := by
    by_contra! h
    have : ∑ y, w y ≤ 0 := Finset.sum_nonpos fun y _ ↦ h y
    linarith
  let p : {v : Set (Vec d) → ℝ≥0∞ // (∀ Q ∈ 𝒬, v Q ≤ 1) ∧ ∃ Q ∈ 𝒬, 0 < v Q} := ⟨P, fun Q hQ ↦ by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [hP]
    exact ENNReal.ofReal_le_one.2 (hle y), by
    obtain ⟨y, hy⟩ := hpos
    exact ⟨e y, Finset.mem_image_of_mem _ (Finset.mem_univ y), by
      rw [hP]; exact ENNReal.ofReal_pos.2 hy⟩⟩
  have hsum (g : ℝ → ℝ) (hg : g 0 = 0) : ∑ Q ∈ 𝒬 with 0 < P Q, g (P Q).toReal = ∑ y, g (w y) := by
    rw [Finset.sum_filter, Finset.sum_image fun _ _ _ _ h ↦ he h]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hP, ENNReal.toReal_ofReal (h0 y)]
    split_ifs with h
    · rfl
    · rw [ENNReal.ofReal_pos, not_lt] at h
      rw [le_antisymm h (h0 y), hg]
  have hZ (q : ℝ) (hq : 0 < q) : Curvature.partitionSum 𝒬 P q = ∑ y, w y ^ q := by
    rw [Curvature.partitionSum, hsum (fun x ↦ x ^ q) (Real.zero_rpow hq.ne')]
  have hf : (fun q : ℝ ↦ a⁻¹ * Real.logb 3 (∑ᶠ y, w y ^ q)) =ᶠ[𝓝 1]
      fun q ↦ (a * Real.log 3)⁻¹ * Real.log (Curvature.partitionSum 𝒬 P q) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with q hq
    rw [hZ q hq, finsum_eq_sum_of_fintype, Real.logb, mul_inv]
    ring
  rw [hf.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : deriv (fun q ↦ (a * Real.log 3)⁻¹ * Real.log (Curvature.partitionSum 𝒬 P q)) =
      fun q ↦ (a * Real.log 3)⁻¹ * Curvature.tiltedLogMean 𝒬 P q :=
    funext fun q ↦ ((Curvature.hasDerivAt_log_partitionSum p q).const_mul _).deriv
  rw [h2, ((Curvature.hasDerivAt_tiltedLogMean p 1).const_mul _).deriv]
  congr 1
  have hone : ∑ Q ∈ 𝒬 with 0 < P Q, (P Q).toReal ^ (1 : ℝ) = 1 := by
    rw [hsum (fun x ↦ x ^ (1 : ℝ)) (Real.zero_rpow one_ne_zero)]
    simpa using h1
  have e1 := hsum (fun x ↦ x ^ (1 : ℝ) * Real.log x) (by simp)
  have e2 := hsum (fun x ↦ x ^ (1 : ℝ) * Real.log x ^ 2) (by simp)
  unfold tiltedLogVariance
  change (∑ Q ∈ 𝒬 with 0 < P Q, (P Q).toReal ^ (1 : ℝ) * Real.log (P Q).toReal ^ 2) /
    (∑ Q ∈ 𝒬 with 0 < P Q, (P Q).toReal ^ (1 : ℝ)) -
    ((∑ Q ∈ 𝒬 with 0 < P Q, (P Q).toReal ^ (1 : ℝ) * Real.log (P Q).toReal) / ∑ Q ∈ 𝒬 with 0 < P Q,
      (P Q).toReal ^ (1 : ℝ)) ^ 2 = _
  rw [hone, e1, e2, div_one, div_one]
  simp only [Real.rpow_one]

/-- The variance under a probability does not depend on constants. -/
private theorem variance_affine {I : Type*} [Fintype I] {w a b : I → ℝ}
    (h1 : ∑ y, w y = 1) {σ t : ℝ}
    (h : ∀ y, w y ≠ 0 → a y = σ * b y + t) :
    ∑ y, w y * a y ^ 2 - (∑ y, w y * a y) ^ 2 =
      σ ^ 2 * (∑ y, w y * b y ^ 2 - (∑ y, w y * b y) ^ 2) := by
  have e1 : ∑ y, w y * a y = σ * ∑ y, w y * b y + t := by
    calc _ = ∑ y, (σ * (w y * b y) + w y * t) := Finset.sum_congr rfl fun y _ ↦ by
          by_cases hy : w y = 0
          · simp [hy]
          · rw [h y hy]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
  have e2 : ∑ y, w y * a y ^ 2 = σ ^ 2 * ∑ y, w y * b y ^ 2 + 2 * σ * t * ∑ y, w y * b y +
    t ^ 2 := by
    calc _ = ∑ y, (σ ^ 2 * (w y * b y ^ 2) + 2 * σ * t * (w y * b y) + w y * t ^ 2) :=
           Finset.sum_congr rfl fun y _ ↦ by
          by_cases hy : w y = 0
          · simp [hy]
          · rw [h y hy]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_mul, h1, one_mul]
  rw [e1, e2]
  ring

/-- The variance of `log w` for the normalized weights `w` of nonnegative densities `Y`, in terms of
`z = (log Y - m) / σ`. -/
theorem variance_log_cellWeight {I : Set (Fin d → ℤ)} [Fintype I] [Nonempty I] {Y : I → ℝ}
    (h0 : ∀ y, 0 ≤ Y y) {m σ : ℝ} (hσ : σ ≠ 0) :
    ∑ y, Height.cellWeight Y y * Real.log (Height.cellWeight Y y) ^ 2 -
      (∑ y, Height.cellWeight Y y * Real.log (Height.cellWeight Y y)) ^ 2 =
      σ ^ 2 * (∑ y, Height.cellWeight Y y * ((Real.log (Y y) - m) / σ) ^ 2 -
        (∑ y, Height.cellWeight Y y * ((Real.log (Y y) - m) / σ)) ^ 2) := by
  have h1 := (Height.cellWeight_nonneg_sum h0).2
  by_cases hs : ∑ y, Y y = 0
  · have hY (y : I) : Y y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ h0 y).1 hs y
      (Finset.mem_univ y)
    refine variance_affine h1 (t := m + Real.log (Nat.card I : ℝ)⁻¹) fun y _ ↦ ?_
    rw [Height.cellWeight, finsum_eq_sum_of_fintype, ite_eq_left hs, hY, Real.log_zero]
    field_simp
    ring
  · refine variance_affine h1 (t := m - Real.log (∑ y, Y y)) fun y hy ↦ ?_
    rw [Height.cellWeight, finsum_eq_sum_of_fintype, ite_eq_right hs] at hy ⊢
    rw [Real.log_div (fun h ↦ hy (by rw [h, zero_div])) hs]
    field_simp
    ring

end ScalarMultifractal.Typical.Fluctuations
