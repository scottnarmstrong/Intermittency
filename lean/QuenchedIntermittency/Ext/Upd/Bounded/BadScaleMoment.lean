module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuenchedIntermittency.Ext.Upd.Bounded.ExpTail
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The bad scales and the product of the three factors

The second factor of (e.b.holder) (`sections/10-bounded.tex:122-128`), and the combination of the
three factors of the one-cell bound (e.b.one). -/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The second factor: the tail (e.b.Zbad) gives `E e^{QB} ≤ 7 exp(Q + Q C γ N)` for `4Qγ ≤ c`. -/
theorem lintegral_exp_badScales_le [IsProbabilityMeasure μ] {B : Ω → ℕ} (hB : Measurable B)
    {C c γ Q N : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hQ : 0 < Q) (hN : 0 < N) (hQγ : 4 * Q * γ ≤ c)
    (hB₁ : ∀ ω, (B ω : ℝ) ≤ N + 1)
    (htail : ∀ θ : ℝ, C * γ ≤ θ → θ ≤ 1 → μ {ω | θ * N ≤ (B ω : ℝ) - 1} ≤
      ENNReal.ofReal (6 * Real.exp (-(c * θ * N / (2 * γ))))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Q * B ω)) ∂μ ≤
      ENNReal.ofReal (7 * Real.exp (Q + Q * (C * γ * N))) := by
  have hm : Measurable fun ω ↦ (B ω : ℝ) := measurable_from_nat.comp hB
  have h := lintegral_exp_le_of_tail_above (μ := μ) (Y := fun ω ↦ Q * ((B ω : ℝ) - 1))
    (by fun_prop) (A := 6) (T := Q * (C * γ * N)) (by norm_num) (by positivity) fun t ht ↦ by
      let θ := t / (Q * N)
      have hθ : Q * (θ * N) = t := by dsimp only [θ]; field_simp
      by_cases h1 : θ ≤ 1
      · have hsub : {ω | t < Q * ((B ω : ℝ) - 1)} ⊆ {ω | θ * N ≤ (B ω : ℝ) - 1} := fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, ← hθ] at hω
          exact (lt_of_mul_lt_mul_left hω hQ.le).le
        refine (measure_mono hsub).trans ((htail θ ?_ h1).trans (ENNReal.ofReal_le_ofReal ?_))
        · rw [le_div_iff₀ (by positivity)]
          linarith
        · have ht₀ : 0 ≤ θ * N := by
            have : 0 ≤ t := le_trans (by positivity) ht
            dsimp only [θ]; positivity
          gcongr
          rw [le_div_iff₀ (by positivity), ← hθ]
          calc
            _ = 4 * Q * γ * (θ * N) := by ring
            _ ≤ c * (θ * N) := by gcongr
            _ = _ := by ring
      · have hempty : {ω | t < Q * ((B ω : ℝ) - 1)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ by
            rw [Set.mem_ofPred_eq, ← hθ] at hω
            have h2 := lt_of_mul_lt_mul_left hω hQ.le
            have h3 := mul_lt_mul_of_pos_right (lt_of_not_ge h1) hN
            linarith [hB₁ ω]
        rw [hempty, measure_empty]
        exact zero_le
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp Q) *
        ENNReal.ofReal (Real.exp (Q * ((B ω : ℝ) - 1))) ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (Real.exp Q) *
        ENNReal.ofReal ((1 + 6) * Real.exp (Q * (C * γ * N))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]
      congr 1
      ring

/-- (e.b.holder) with the product of the three factors bounded by the sum of their cubes. -/
theorem lintegral_rpow_le_of_three_factors {X Z B S : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    (hZ : Measurable Z) (hZ₀ : ∀ ω, 0 ≤ Z ω) (hB : Measurable B) {c p K₁ K₂ K₃ : ℝ}
    (hc : 0 < c) (hp : 0 ≤ p) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hXle : ∀ᵐ ω ∂μ, X ω ≤ c * Z ω * Real.exp (c * B ω + c * S ω))
    (h₁ : ∫⁻ ω, ENNReal.ofReal (Z ω ^ (3 * p)) ∂μ ≤ ENNReal.ofReal K₁)
    (h₂ : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * c * p * B ω)) ∂μ ≤ ENNReal.ofReal K₂)
    (h₃ : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * c * p * S ω)) ∂μ ≤ ENNReal.ofReal K₃) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ ≤ ENNReal.ofReal (c ^ p * (K₁ + K₂ + K₃)) := by
  have cubes {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
    let s := max x (max y z)
    have hxs : x ≤ s := le_max_left _ _
    have hys : y ≤ s := (le_max_left _ _).trans (le_max_right _ _)
    have hzs : z ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    have hs : s ^ 3 ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
      have := pow_nonneg hx 3; have := pow_nonneg hy 3; have := pow_nonneg hz 3
      rcases max_choice x (max y z) with h | h
      · rw [show s = x from h]; linarith
      · rcases max_choice y z with h' | h' <;> rw [show s = _ from h.trans h'] <;> linarith
    calc
      _ ≤ s * s * s := by gcongr
      _ = s ^ 3 := by ring
      _ ≤ _ := hs
  have hcube (x : ℝ) : Real.exp (c * x) ^ p = Real.exp (c * p * x) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hcube' (x : ℝ) : Real.exp (c * p * x) ^ 3 = Real.exp (3 * c * p * x) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (X ω ^ p) ≤ ENNReal.ofReal (c ^ p) *
      (ENNReal.ofReal (Z ω ^ (3 * p)) + ENNReal.ofReal (Real.exp (3 * c * p * B ω)) +
        ENNReal.ofReal (Real.exp (3 * c * p * S ω))) := by
    filter_upwards [hXle] with ω hω
    have hzp : 0 ≤ Z ω ^ p := Real.rpow_nonneg (hZ₀ ω) p
    have hz3 : (Z ω ^ p) ^ 3 = Z ω ^ (3 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hZ₀ ω), mul_comm]; norm_num
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (hZ₀ ω) _) (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (add_nonneg (Real.rpow_nonneg (hZ₀ ω) _) (Real.exp_pos _).le)
        (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ (c * Z ω * Real.exp (c * B ω + c * S ω)) ^ p := Real.rpow_le_rpow (hX ω) hω hp
      _ = c ^ p * (Z ω ^ p * Real.exp (c * p * B ω) * Real.exp (c * p * S ω)) := by
        rw [Real.mul_rpow (mul_nonneg hc.le (hZ₀ ω)) (Real.exp_pos _).le,
          Real.mul_rpow hc.le (hZ₀ ω), Real.exp_add,
          Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, hcube, hcube]
        ring
      _ ≤ _ := by
        have h := cubes hzp (Real.exp_pos (c * p * B ω)).le (Real.exp_pos (c * p * S ω)).le
        rw [hz3, hcube', hcube'] at h
        exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.le _)
  have hZm : Measurable fun ω ↦ ENNReal.ofReal (Z ω ^ (3 * p)) := (hZ.pow_const _).ennreal_ofReal
  have hBm : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (3 * c * p * B ω)) := by fun_prop
  have hZBm : Measurable fun ω ↦ ENNReal.ofReal (Z ω ^ (3 * p)) +
      ENNReal.ofReal (Real.exp (3 * c * p * B ω)) := hZm.add hBm
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hZBm,
    lintegral_add_left hZm, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
    ENNReal.ofReal_add (add_nonneg hK₁ hK₂) hK₃, ENNReal.ofReal_add hK₁ hK₂]
  gcongr

end QuenchedIntermittency
