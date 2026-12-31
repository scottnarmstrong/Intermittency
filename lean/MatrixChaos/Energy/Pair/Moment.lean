module

public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Frozen.hasLaw_log_norm_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Pointwise moments of the energy density

The moments follow from the fixed-time length law of the dyadic Euler limit.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

omit [MeasurableSpace Ω] in
/-- The scalar energy in direction `e` is the normalized squared length. -/
theorem energyDensity_quadratic_eq (β : ℝ)
    (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) (e : Fin d → ℝ) :
    e ⬝ᵥ (energyDensity σS2 σΩ2 β E t ω x *ᵥ e) =
      Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) * euclidNorm (E t ω x *ᵥ e) ^ 2 := by
  rw [energyDensity, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, euclidNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((E t ω x *ᵥ e) i)

/-- The integer moments of the scalar energy at a fixed point, with integrability. -/
theorem integrable_pow_energyDensity_sepChaos (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (q : ℕ) :
    Integrable (fun ω =>
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) ^ q) P ∧
    ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) ^ q ∂P =
      Real.exp (energyExponent d σS2 β / 2 * q * ((q : ℝ) - 1) * t) := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hG, hEq⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
  obtain ⟨hi, hI⟩ := (hasLaw_log_norm_leftBrownian hd hS.le hΩ hne hG β he t).2
    ((2 * q : ℕ) : ℝ)
  have hfun : ∀ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β
      (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) ^ q =
      Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) ^ q *
        euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ ((2 * q : ℕ) : ℝ) := by
    intro ω
    rw [energyDensity_quadratic_eq, mul_pow, ← pow_mul, Real.rpow_natCast, hEq]
  simp_rw [hfun]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hI, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  congr 1
  unfold energyExponent tensorAExp tensorA
  ring

/-- Scalar energies at two points have an integrable product, bounded by their common
second moment. -/
theorem integral_energyDensity_pair_le_moment (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    Integrable (fun ω =>
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) *
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω y *ᵥ e))) P ∧
    ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ e)) *
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω y *ᵥ e)) ∂P ≤
      Real.exp (energyExponent d σS2 β * t) := by
  let f (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω z *ᵥ e)
  change Integrable (fun ω => f x ω * f y ω) P ∧
    ∫ ω, f x ω * f y ω ∂P ≤ Real.exp (energyExponent d σS2 β * t)
  have h₁ (z : EuclideanSpace ℝ (Fin d)) : Integrable (f z) P := by
    simpa only [f, pow_one] using
      (integrable_pow_energyDensity_sepChaos hd hS hΩ hk₀ hk₀1 hX β t z he 1).1
  have h₂ (z : EuclideanSpace ℝ (Fin d)) := integrable_pow_energyDensity_sepChaos
    hd hS hΩ hk₀ hk₀1 hX β t z he 2
  change ∀ z, Integrable (fun ω => f z ω ^ 2) P ∧ _ at h₂
  have havg : Integrable (fun ω => (f x ω ^ 2 + f y ω ^ 2) * (1 / 2)) P :=
    ((h₂ x).1.add (h₂ y).1).mul_const _
  have hle (ω : Ω) : f x ω * f y ω ≤ (f x ω ^ 2 + f y ω ^ 2) * (1 / 2) := by
    nlinarith only [sq_nonneg (f x ω - f y ω)]
  have hnonneg (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) : 0 ≤ f z ω := by
    dsimp only [f]
    rw [energyDensity_quadratic_eq]
    positivity
  have hi := havg.mono' ((h₁ x).aestronglyMeasurable.mul (h₁ y).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      change ‖f x ω * f y ω‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (hnonneg x ω) (hnonneg y ω))]
      exact hle ω)
  refine ⟨hi, (integral_mono hi havg hle).trans_eq ?_⟩
  rw [integral_mul_const, integral_add (h₂ x).1 (h₂ y).1, (h₂ x).2, (h₂ y).2]
  have hExp : energyExponent d σS2 β / 2 * (2 : ℕ) * (((2 : ℕ) : ℝ) - 1) * t =
      energyExponent d σS2 β * t := by norm_num
  rw [hExp]
  ring

end MatrixChaos.Energy
