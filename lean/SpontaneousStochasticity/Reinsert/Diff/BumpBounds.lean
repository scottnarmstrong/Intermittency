module

public import Homogenization.Ambient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Uniform derivative bounds for the dilated reinsertion bump -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization

/-- After dilation by the cube side, the fixed bump contributes inverse
powers of that side for its first and second derivatives. -/
theorem reinsertion_dilated_bump_bounds {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r →
      let χ := fun x => (1 / 2 : ℝ) * ζ (r⁻¹ • x)
      ContDiff ℝ 2 χ ∧ ∀ x,
        ‖χ x‖ ≤ C ∧ ‖fderiv ℝ χ x‖ ≤ C * r⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C * (r⁻¹)^2 := by
  have hd := hζ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  obtain ⟨C₀, hC₀⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨C₁, hC₁⟩ := hd.continuous.bounded_above_of_compact_support (hζc.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := (hd.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    ((hζc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  let C := max 1 (max C₀ (max C₁ C₂))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₁ : C₁ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc₂ : C₂ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro r hr χ
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  let a : ℝ := (1 / 2) * r⁻¹
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hχ : ContDiff ℝ 2 χ := contDiff_const.mul (hζ.comp (contDiff_id.const_smul _))
  have h₁ : fderiv ℝ χ = fun x => a • fderiv ℝ ζ (r⁻¹ • x) := by
    funext x
    change fderiv ℝ (fun y => (1 / 2 : ℝ) • ζ (r⁻¹ • y)) x = _
    have H : DifferentiableAt ℝ (fun y : Vec d => ζ (r⁻¹ • y)) x :=
      (hζ.comp (contDiff_id.const_smul r⁻¹)).differentiable (by norm_num) x
    rw [fderiv_fun_const_smul H, fderiv_comp_smul, smul_smul]
  have h₂ (x : Vec d) : fderiv ℝ (fderiv ℝ χ) x =
      (a * r⁻¹) • fderiv ℝ (fderiv ℝ ζ) (r⁻¹ • x) := by
    have H : DifferentiableAt ℝ (fun y : Vec d => fderiv ℝ ζ (r⁻¹ • y)) x :=
      (hd.comp (contDiff_id.const_smul r⁻¹)).differentiable (by norm_num) x
    rw [h₁, fderiv_fun_const_smul H, fderiv_comp_smul, smul_smul]
  refine ⟨hχ, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [show χ x = (1 / 2 : ℝ) * ζ (r⁻¹ • x) from rfl, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((hC₀ _).trans hc₀)
  · rw [h₁, norm_smul, Real.norm_of_nonneg ha]
    calc
      _ ≤ a * C := mul_le_mul_of_nonneg_left ((hC₁ _).trans hc₁) ha
      _ ≤ _ := by dsimp only [a]; nlinarith only [mul_nonneg hC.le hr']
  · rw [h₂]
    calc
      _ ≤ ‖a * r⁻¹‖ * ‖fderiv ℝ (fderiv ℝ ζ) (r⁻¹ • x)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        change ‖(a * r⁻¹) • (fderiv ℝ (fderiv ℝ ζ) (r⁻¹ • x) y)‖ ≤ _
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ ζ) (r⁻¹ • x)).le_opNorm y)
          (norm_nonneg (a * r⁻¹))).trans_eq (mul_assoc _ _ _).symm
      _ ≤ (a * r⁻¹) * C := by
        rw [Real.norm_of_nonneg (mul_nonneg ha hr')]
        exact mul_le_mul_of_nonneg_left ((hC₂ _).trans hc₂) (mul_nonneg ha hr')
      _ ≤ _ := by dsimp only [a]; nlinarith only [mul_nonneg hC.le (sq_nonneg r⁻¹)]

end SpontaneousStochasticity.Reinsert
