module

public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepChaos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Energy.Pair.Decorrelation
import MatrixChaos.Energy.Pair.Moment
import MatrixChaos.Frozen.energy_pair_bounds
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! # Two-point energy moments at every time, in terms of `|x - y|`

The bound `E[(e · 𝓟_t(x) e)(e · 𝓟_t(y) e)] ≤ (|x - y| ∧ 1)^{-a_E}` for every `t`, and the matching
lower bound `c |x - y|^{-a_E}` at all large integer times for `|x - y| < 1`
(`sections/09-pf-energy.tex:35-42`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ}

/-- `a_E ≥ 0`. -/
theorem energyL2_exponent_nonneg {σS2 : ℝ} (hS : 0 ≤ σS2) (β : ℝ) :
    0 ≤ energyExponent d σS2 β := by
  unfold energyExponent tensorB
  positivity

/-- The upper bound, uniformly in time. -/
theorem energyL2_integral_pair_le (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) *
        (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω y *ᵥ e)) ∂P ≤
      (min ‖x - y‖ 1) ^ (-energyExponent d σS2 β) := by
  have hk₀ := SatisfiesK2.satisfiesK1 hd hk
  have hk₀1 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  have ha : 0 ≤ energyExponent d σS2 β := energyL2_exponent_nonneg hS.le β
  set m := min ‖x - y‖ 1 with hm
  have hm0 : 0 < m := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hxy)) one_pos
  have hlog : 0 ≤ -Real.log m := neg_nonneg.2 (Real.log_nonpos hm0.le (min_le_right _ _))
  have hpow (s : ℝ) (hs : s ≤ -Real.log m) :
      Real.exp (energyExponent d σS2 β * s) ≤ m ^ (-energyExponent d σS2 β) := by
    rw [Real.rpow_def_of_pos hm0, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hs ha).trans_eq (by ring)
  have hmoment (s : ℝ≥0) :=
    (integral_energyDensity_pair_le_moment hd hS hΩ hk₀ hk₀1 hX β s x y he).2
  rcases le_total (t : ℝ) (-Real.log m) with h | h
  · exact (hmoment t).trans (hpow _ h)
  set s : ℝ≥0 := ⟨-Real.log m, hlog⟩
  have hsep : Real.exp (-(s : ℝ)) ≤ ‖x - y‖ := by
    change Real.exp (- -Real.log m) ≤ _
    rw [neg_neg, Real.exp_log hm0]
    exact min_le_left _ _
  rw [integral_energyDensity_pair_eq_of_separated hd hS hΩ hk hk₀1 hX β
    (show s ≤ t from NNReal.coe_le_coe.1 h) x y hsep he]
  exact (hmoment s).trans (hpow _ le_rfl)

/-- The lower bound at large integer times, from (e.energy.pair); `c` depends only on
`(d, 𝖢, β, k₀)`. -/
theorem energyL2_exists_le_integral_pair (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y → ‖x - y‖ < 1 →
      ∀ᶠ n : ℕ in atTop, c * ‖x - y‖ ^ (-energyExponent d σS2 β) ≤
        ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) n ω x *ᵥ e)) *
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) n ω y *ᵥ e)) ∂P := by
  obtain ⟨c, hc, h⟩ := energy_pair_bounds hd hS hΩ hβ k₀
  refine ⟨c, hc, fun x y hxy hlt => ?_⟩
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  filter_upwards [eventually_ge_atTop ⌈Real.log (1 / ‖x - y‖)⌉₊] with n hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    (h φ hk P X hX n e he x y hρ hlt).2.1
  rw [min_eq_right hn, Real.rpow_def_of_pos hρ, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log (1 / ‖x - y‖)))
    (energyL2_exponent_nonneg (d := d) hS.le β)
  rw [one_div, Real.log_inv] at this ⊢
  linarith

end MatrixChaos.Energy
