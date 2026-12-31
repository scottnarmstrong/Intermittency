module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
import MatrixChaos.Frozen.hasLaw_log_norm_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian

/-! The fixed-time moment of the quadratic energy density. -/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The moment of the energy density in a unit direction, from the fixed-time length law. -/
theorem integral_energyDensity_quad_rpow (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (q : ℝ) :
    Integrable (fun ω => (e ⬝ᵥ (energyDensity σS2 σΩ2 β E' t ω x *ᵥ e)) ^ q) P ∧
      ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β E' t ω x *ᵥ e)) ^ q ∂P =
        Real.exp (energyExponent d σS2 β * q * (q - 1) / 2 * t) := by
  obtain ⟨hG, hEq⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk₀ hk₀1 hX β x
  obtain ⟨hint, hmoment⟩ := (hasLaw_log_norm_leftBrownian hd hS hΩ hne hG β he t).2 (2 * q)
  let c := tensorC σS2 σΩ2 * β ^ 2 * t
  have hrep : (fun ω => (e ⬝ᵥ (energyDensity σS2 σΩ2 β E' t ω x *ᵥ e)) ^ q) =ᵐ[P]
      fun ω => Real.exp (-c * q) * euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ (2 * q) := by
    have hpoint : (fun ω => E' t ω x) =ᵐ[P] leftBrownian hG β t := by
      rw [← hEq t]
      exact hE'.2 t x
    filter_upwards [hpoint] with ω hω
    let v := leftBrownian hG β t ω *ᵥ e
    have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    simp only [energyDensity, hω, smul_mulVec, dotProduct_smul,
      ← mulVec_mulVec, dotProduct_transpose_mulVec, smul_eq_mul]
    change (Real.exp (-c) * (v ⬝ᵥ v)) ^ q = Real.exp (-c * q) * euclidNorm v ^ (2 * q)
    rw [Real.mul_rpow (Real.exp_nonneg _) hv, ← Real.exp_mul, euclidNorm,
      Real.rpow_mul (Real.sqrt_nonneg _) 2 q]
    simp only [Real.rpow_two, Real.sq_sqrt hv]
  refine ⟨(hint.const_mul _).congr hrep.symm, ?_⟩
  rw [integral_congr_ae hrep, integral_const_mul, hmoment, ← Real.exp_add]
  congr 1
  dsimp only [c, energyExponent, tensorAExp, tensorA]
  ring

end MatrixChaos.Energy
