module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Frozen.integral_frobNorm_sepM_sq
import MatrixChaos.Separable.Sharp.Divergence

/-! Proof of `MatrixChaos.tendsto_integral_frobNorm_sepM_sq_atTop`: Theorem 4.4(ii): `E|M_t(f)|_F²` diverges as
`t → ∞` when `β² c(𝖢) ≥ d`, from the second-moment identity and the divergence of the double integral. -/

/-! Theorem 4.4(ii): the identity `E|M_t(f)|_F² = d ∬ f(x) f(y) e^{α_β K_t(x, y)}` and the divergence of the double
integral (`Separable/Sharp/Divergence`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem tendsto_integral_frobNorm_sepM_sq_atTop (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (_hk₀0 : ∀ z, 0 ≤ k₀ z) {β : ℝ}
    (hα : (d : ℝ) ≤ β ^ 2 * tensorC σS2 σΩ2)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ¬ f =ᵐ[volume] 0) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, frobNorm (sepM E' t f ω) ^ 2 ∂P) atTop atTop := by
  -- the source assumes `k₀ ≥ 0`; the lower bound `e.pf.sep.kernel` does not need it
  simp only [fun t => (MatrixChaos.integral_frobNorm_sepM_sq hd hS hΩ hne hk₀ hk₀1 hX β hE'
    hfm hfb hfs t).2]
  exact (Separable.tendsto_integral_integral_exp_kernelK_atTop (by omega) hk₀ hk₀1 hα hfm hfb
    hfs hf0).const_mul_atTop (Nat.cast_pos.2 (by omega))

end MatrixChaos.Provider
