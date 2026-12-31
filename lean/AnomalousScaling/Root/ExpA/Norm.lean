module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Root.ExpA.Polynomial
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The norm of the four polynomial coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The constant coefficient and the common positive-degree coefficient, after applying
the geometric discount. -/
theorem rootCubic_norm_coefficients {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F X : Ω → ℝ≥0∞} (hFm : Measurable F) (hXm : Measurable X)
    {q γ CF A CG CS v w ζ piBound : ℝ} {CP : ℝ≥0∞}
    (hq : 1 ≤ q) (hqγ : q * γ ≤ 1) (hCF : 0 ≤ CF) (hA : 1 ≤ A)
    (hCS : 0 ≤ CS) (hv : 0 ≤ v) (hw : 0 ≤ w) (hpiBound : 0 ≤ piBound)
    (hCPtop : CP ≠ ∞) (hvw : w * (1 + v) ^ 4 ≤ CG * piBound) (hζ : ζ ≤ CS * √(q * γ))
    (hFq : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (CF * √(q * γ) * piBound))
    (hXq : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * (1 + v) * √(q * γ)))
    (hXq₄ : eLpNorm X (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (A * (1 + v) * √(4 * q * γ))) :
    let P := fun ω ↦ (1 + X ω) ^ 3
    let Z := fun ω ↦ P ω * X ω + X ω + ENNReal.ofReal ζ
    let f₀ := fun ω ↦ CP * (F ω + ENNReal.ofReal w * Z ω)
    let f := fun ω ↦ (CP * ENNReal.ofReal w * 3) * P ω
    eLpNorm f₀ (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (CP.toReal * (CF + CG * (137 * A ^ 4 + CS)) * √(q * γ) * piBound) ∧
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (CP.toReal * (CG * (3 * (136 * A ^ 4))) * piBound) := by
  intro P Z f₀ f
  let C₀ := CP.toReal * (CF + CG * (137 * A ^ 4 + CS))
  let C₁ := CP.toReal * (CG * (3 * (136 * A ^ 4)))
  have hq0 := zero_lt_one.trans_le hq
  have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hA' : 1 ≤ A * (1 + v) :=
    hA.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hv]))
  have hK := rootCubic_moments hXm hA' hq hqγ hXq hXq₄
  have hW : w ≤ CG * piBound := (le_mul_of_one_le_right hw (one_le_pow₀ (by linarith only [hv]))).trans hvw
  have hPm : Measurable P := (measurable_const.add hXm).pow_const (3 : ℕ)
  have hZm : Measurable Z := ((hPm.mul hXm).add hXm).add_const _
  have hCconst : eLpNorm (fun _ : Ω ↦ ENNReal.ofReal ζ)
      (ENNReal.ofReal q) μ = ENNReal.ofReal ζ := by
    rw [eLpNorm_const' _ (by simp [hq0]) ENNReal.ofReal_ne_top, measure_univ]
    simp
  have hZq : eLpNorm Z (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((137 * (A * (1 + v)) ^ 4 + CS) * √(q * γ)) := by
    refine ((eLpNorm_add_le hq').trans (add_le_add ((eLpNorm_add_le hq').trans
      (add_le_add hK.1 hXq)) (hCconst.le.trans (ENNReal.ofReal_le_ofReal hζ)))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hk : A * (1 + v) ≤ (A * (1 + v)) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hA' (show 1 ≤ 4 by decide)
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg (q * γ))])
  change eLpNorm f₀ (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C₀ * √(q * γ) * piBound) ∧
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C₁ * piBound)
  constructor
  ·
    change eLpNorm (fun ω ↦ CP * (F + (fun ω ↦ ENNReal.ofReal w * Z ω)) ω) _ _ ≤ _
    rw [rootMoment_const_mul (hFm.add (hZm.const_mul _)) hq0]
    refine (mul_le_mul_right (eLpNorm_add_le hq') _).trans ?_
    rw [rootMoment_const_mul hZm hq0]
    refine (mul_le_mul_right (add_le_add hFq (mul_le_mul_right hZq _)) _).trans ?_
    rw [← ENNReal.ofReal_toReal hCPtop, ← ENNReal.ofReal_mul hw,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    dsimp only [C₀]
    rw [mul_assoc CP.toReal, mul_assoc CP.toReal]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    have h₁ := mul_le_mul_of_nonneg_right hvw (show 0 ≤ 137 * A ^ 4 * √(q * γ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hW (show 0 ≤ CS * √(q * γ) by positivity)
    nlinarith only [h₁, h₂]
  ·
    rw [rootMoment_const_mul hPm hq0]
    refine (mul_le_mul_right hK.2 _).trans ?_
    rw [← ENNReal.ofReal_toReal hCPtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hh := mul_le_mul_of_nonneg_right hvw
      (show 0 ≤ CP.toReal * 3 * (136 * A ^ 4) by positivity)
    dsimp only [C₁]
    nlinarith only [hh]

end AnomalousScaling.Root
