module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.radialHarmonic
import MatrixChaos.Angular.Regularity.Radial
import MatrixChaos.Angular.SmallTime.Expansion
import MatrixChaos.Frozen.angularGenerator_radialHarmonic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # One small-time step for `g = radialHarmonic p h`

For `0 ≤ s ≤ 1` and `y ≠ 0`, `E g(𝐅_s y) = (1 + s A_d(p, j)) g(y) + O(s^{3/2} |y|^p)`, with the constant
independent of `s` and `y`: the small-time expansion of `Angular/SmallTime/` at unit vectors (with the Taylor
bounds of `Angular/Regularity/`, the drift `𝓛g = A g` of Proposition 2.10), extended to all `y ≠ 0` by
homogeneity. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem angularEigen_dotProduct_self_nonneg (y : Fin d → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem angularEigen_euclidNorm_pos {y : Fin d → ℝ} (hy : y ≠ 0) : 0 < euclidNorm y :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (angularEigen_dotProduct_self_nonneg y) fun h =>
    hy (dotProduct_self_eq_zero.mp h.symm))

private theorem angularEigen_rpow_le (r p : ℝ) (hr : 0 < r) :
    r ^ p ≤ r ^ |p| + r ^ (-|p|) := by
  rcases le_or_gt 1 r with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self p)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hr h1.le (neg_abs_le p)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))

/-- Unit vectors: the constant of the small-time expansion with the Taylor and growth bounds of `g`. -/
private theorem angularEigen_step_unit (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (p : ℝ)
    {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ≥0, s ≤ 1 → ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
      |∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ e) ∂P -
        (1 + s * angularEigenvalue d p j) * radialHarmonic p h e| ≤ K * (s : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_abs_radialHarmonic_le p hh
  obtain ⟨C₂, hC₂, ht⟩ := exists_taylor_radialHarmonic p hh
  obtain ⟨K₀, hK₀, hK⟩ := exists_abs_integral_comp_mulVec_brownianSL_sub_le hd hG |p|
  refine ⟨K₀ * (C₁ + 3 * C₂), by positivity, fun s hs e he => ?_⟩
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  obtain ⟨hL, hM, hT⟩ := ht e he
  have hgrowth : ∀ y : Fin d → ℝ, y ≠ 0 → |radialHarmonic p h y| ≤
      C₁ * (euclidNorm y ^ |p| + euclidNorm y ^ (-|p|)) := fun y hy =>
    (hb y hy).trans (mul_le_mul_of_nonneg_left
      (angularEigen_rpow_le _ _ (angularEigen_euclidNorm_pos hy)) hC₁)
  obtain ⟨-, hmain⟩ := hK (radialHarmonic p h) e _ _ C₁ C₂ (measurable_radialHarmonic p hh) he
    hgrowth hT s hs
  have hgen : ((((d : ℝ) + 1) * (angularHessian (radialHarmonic p h) e).trace -
      2 * (e ⬝ᵥ (angularHessian (radialHarmonic p h) e *ᵥ e))) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2))) =
      angularEigenvalue d p j * radialHarmonic p h e := by
    rw [← angularGenerator_radialHarmonic hd p hh he0, angularGenerator_eq_angularHessian, he, mul_one]
  rw [hgen] at hmain
  rw [show ∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ e) ∂P -
      (1 + s * angularEigenvalue d p j) * radialHarmonic p h e =
      ∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ e) ∂P - radialHarmonic p h e -
        s * (angularEigenvalue d p j * radialHarmonic p h e) by ring]
  refine hmain.trans ?_
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg s.2 _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK₀) hs0
  rw [abs_of_nonneg hC₁, abs_of_nonneg hC₂]
  linarith

/-- Small-time step for `g(y) = |y|^p h(y/|y|)`, uniformly in `s ≤ 1` and `y ≠ 0`. -/
theorem exists_abs_integral_radialHarmonic_brownianSL_sub_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : IsSphericalHarmonic j h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ≥0, s ≤ 1 → ∀ y : Fin d → ℝ, y ≠ 0 →
      |∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ y) ∂P -
        (1 + s * angularEigenvalue d p j) * radialHarmonic p h y| ≤
        K * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ p := by
  obtain ⟨K, hK, hu⟩ := angularEigen_step_unit hd hG p hh
  refine ⟨K, hK, fun s hs y hy => ?_⟩
  have hc := angularEigen_euclidNorm_pos hy
  have hyy : y ⬝ᵥ y = euclidNorm y ^ 2 := (Real.sq_sqrt (angularEigen_dotProduct_self_nonneg y)).symm
  have he : (euclidNorm y)⁻¹ • y ⬝ᵥ (euclidNorm y)⁻¹ • y = 1 := by
    rw [smul_dotProduct, dotProduct_smul, hyy]
    simp [smul_eq_mul]
    field_simp
  have hy' : y = euclidNorm y • (euclidNorm y)⁻¹ • y := (smul_inv_smul₀ hc.ne' y).symm
  have key := hu s hs _ he
  have hsm : ∀ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ y) =
      euclidNorm y ^ p * radialHarmonic p h (brownianSL hG s ω *ᵥ (euclidNorm y)⁻¹ • y) := fun ω => by
    conv_lhs => rw [hy', Matrix.mulVec_smul]
    exact radialHarmonic_smul p h hc _
  have hgy : radialHarmonic p h y = euclidNorm y ^ p * radialHarmonic p h ((euclidNorm y)⁻¹ • y) := by
    conv_lhs => rw [hy']
    exact radialHarmonic_smul p h hc _
  simp_rw [hsm]
  rw [integral_const_mul, hgy]
  have hcp : 0 < euclidNorm y ^ p := Real.rpow_pos_of_pos hc p
  rw [show euclidNorm y ^ p * (∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ (euclidNorm y)⁻¹ • y) ∂P) -
      (1 + s * angularEigenvalue d p j) * (euclidNorm y ^ p * radialHarmonic p h ((euclidNorm y)⁻¹ • y)) =
      euclidNorm y ^ p * ((∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ (euclidNorm y)⁻¹ • y) ∂P) -
      (1 + s * angularEigenvalue d p j) * radialHarmonic p h ((euclidNorm y)⁻¹ • y)) by ring,
    abs_mul, abs_of_pos hcp]
  calc _ ≤ euclidNorm y ^ p * (K * (s : ℝ) ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left key hcp.le
    _ = _ := by ring

end MatrixChaos
