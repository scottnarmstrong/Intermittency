module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Borel–Cantelli for the scale separations (`sections/06-floor.tex:51-56`)

If `P[Z_m ≥ N] ≤ c e^{-aN}` for the `ℕ`-valued `Z_m`, then almost surely `Z_m ≤ δ m` for all large `m`,
for every `δ > 0` (`Z_m / m → 0`). The paper uses rational `δ`; here `δ = 1/(k+1)`, `k ∈ ℕ`. -/

public section

open MeasureTheory Filter

namespace LagrangianIntermittency

private theorem lifloor_bc_nat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : ℤ → Ω → ℕ)
    {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (htail : ∀ (m : ℤ) (N : ℕ), μ {ω | N ≤ Z m ω} ≤ ENNReal.ofReal (c * Real.exp (-(a * N))))
    (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, (Z m ω : ℝ) < ((m : ℝ)) / (k + 1) := by
  set r : ℝ := Real.exp (-(a / (k + 1))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; simpa using Real.exp_lt_exp.2 (neg_neg_of_pos (by positivity))
  have hbound : ∀ i : ℕ, μ {ω | ((i : ℝ)) / (k + 1) ≤ (Z i ω : ℝ)} ≤ ENNReal.ofReal (c * r ^ i) := by
    intro i
    have hset : {ω | ((i : ℝ)) / (k + 1) ≤ (Z i ω : ℝ)} = {ω | ⌈(i : ℝ) / (k + 1)⌉₊ ≤ Z i ω} := by
      ext ω; exact (Nat.ceil_le (α := ℝ)).symm
    rw [hset]
    refine (htail i _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc))
    rw [hr, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 : a * ((i : ℝ) / (k + 1)) ≤ a * ⌈(i : ℝ) / (k + 1)⌉₊ :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha.le
    nlinarith [h2, show (i : ℝ) * (-(a / (k + 1))) = -(a * ((i : ℝ) / (k + 1))) by ring]
  have hsum : ∑' i : ℕ, μ {ω | ((i : ℝ)) / (k + 1) ≤ (Z i ω : ℝ)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' i : ℕ, ENNReal.ofReal (c * r ^ i)) ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left c)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with i hi
  simpa using hi

/-- Almost surely `Z_m ≤ δ m` for all large `m ∈ ℤ`, for every `δ > 0`. -/
theorem lifloor_scale_ae_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : ℤ → Ω → ℕ)
    {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (htail : ∀ (m : ℤ) (N : ℕ), μ {ω | N ≤ Z m ω} ≤ ENNReal.ofReal (c * Real.exp (-(a * N)))) :
    ∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℤ in atTop, (Z m ω : ℝ) ≤ δ * m := by
  filter_upwards [ae_all_iff.2 (lifloor_bc_nat μ Z hc ha htail)] with ω hω δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  refine eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
  have hm0 : (0 : ℤ) ≤ m := by omega
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have h1 := (hN j (by exact_mod_cast hm)).le
  have h2 : ((j : ℝ)) / (k + 1) ≤ δ * j := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← one_div]; exact hk.le) (Nat.cast_nonneg _)
  simpa using h1.trans h2

/-- If `Z_m ≤ δ m` eventually for every `δ > 0`, then `L + κ Z_m ≤ ε (m - n)` eventually for every
`ε > 0`. -/
theorem lifloor_error_le (L κ : ℝ) (hκ : 0 ≤ κ) (n : ℤ) (Zr : ℤ → ℝ)
    (hZ : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℤ in atTop, Zr m ≤ δ * m) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℤ in atTop, L + κ * Zr m ≤ ε * ((m - n : ℤ) : ℝ) := by
  have hδ : 0 < ε / (2 * (κ + 1)) := by positivity
  filter_upwards [hZ _ hδ, eventually_ge_atTop ⌈2 * (L + ε * n) / ε⌉, eventually_ge_atTop 0]
    with m h1 h2 h3
  have h2' : 2 * (L + ε * n) / ε ≤ m := (Int.le_ceil _).trans (by exact_mod_cast h2)
  rw [div_le_iff₀ hε] at h2'
  have h3' : (0 : ℝ) ≤ m := by exact_mod_cast h3
  have h4 : κ * Zr m ≤ κ * (ε / (2 * (κ + 1)) * m) := mul_le_mul_of_nonneg_left h1 hκ
  have h5 : κ * (ε / (2 * (κ + 1)) * m) ≤ ε / 2 * m := by
    have : κ * (ε / (2 * (κ + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hε.le]
    nlinarith
  push_cast
  nlinarith

end LagrangianIntermittency
