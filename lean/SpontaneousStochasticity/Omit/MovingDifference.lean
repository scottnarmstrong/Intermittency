module

public import SpontaneousStochasticity.Omit.MovingPotential
import SpontaneousStochasticity.Omit.MovingAverageOscillation
import SpontaneousStochasticity.Omit.BoxShift
import Homogenization.HighContrast.Coupled.WeakForm
import Homogenization.Geometry.Translation

/-! # The affine difference under the moving-box operator -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy
open Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem omission_moving_value_integrable {d : ℕ} {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : IntegrableOn f U) (x : Vec d) (r : ℝ) (hr : 0 < r)
    (hx : openCube x r ⊆ U) :
    Integrable (fun y => f (x + y)) (normalizedVolumeMeasureOn (openCube (0 : Vec d) r)) := by
  let Q := openCube (0 : Vec d) r
  have H := measurePreserving_addRight_restrict_translateSet x Q
  have he : translateSet x Q = openCube x r := omission_translate_openCube_origin x r
  have hi := H.integrable_comp_of_integrable (hf.mono_set (he.symm ▸ hx))
  have hv : (volume Q)⁻¹ ≠ ∞ := by
    rw [Classical.volume_openCube_side _ hr]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
  rw [normalizedVolumeMeasureOn_def]
  have heq : f ∘ (fun y : Vec d => y + x) = fun y => f (x + y) := by
    funext y
    exact congrArg f (add_comm y x)
  exact heq ▸ hi.smul_measure hv

/-- On a common event the physical moving average of the expansion
difference has exactly the difference of the moving box gradients. -/
theorem ae_omission_moving_difference {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (a b : ℤ) (hab : a ≤ b) (e : Vec d)
    (F : ShellGradientL2 P) (Fᵢ : Fin d → ShellGradientL2 P) :
    let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
    ∀ᵐ ω ∂P.toMeasure, ∀ (u : H1Function U) (uᵢ : Fin d → H1Function U) (p : Vec d),
      isBlockPotentialOn e F ω u → (∀ i, isBlockPotentialOn (basisVec i) (Fᵢ i) ω (uᵢ i)) →
      let ξ := u - ∑ i, p i • uᵢ i
      ∃ v : H1Function W,
        (∀ x ∈ W, v.toFun x = volumeAverage (openCube x ((3 : ℝ) ^ a)) ξ.toFun) ∧
        v.grad =ᵐ[volume.restrict W] fun x =>
          blockGradientRealization e (omissionBoxAverage hP a F) ω x -
            ∑ i, p i • blockGradientRealization (basisVec i) (omissionBoxAverage hP a (Fᵢ i)) ω x := by
  intro W U
  have hvᵢ := ae_all_iff.2 fun i => ae_omission_moving_potential hP a b hab (basisVec i) (Fᵢ i)
  filter_upwards [ae_omission_moving_potential hP a b hab e F, hvᵢ] with ω hw hwᵢ
  intro u uᵢ p hu huᵢ ξ
  obtain ⟨v₀, hv₀, hgv₀⟩ := hw u hu
  choose vᵢ hvᵢ hgvᵢ using fun i => hwᵢ i (uᵢ i) (huᵢ i)
  let v := v₀ - ∑ i, p i • vᵢ i
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    let r := (3 : ℝ) ^ a
    let η := normalizedVolumeMeasureOn (openCube (0 : Vec d) r)
    have hsub : openCube x r ⊆ U := by
      have hside : r ≤ (3 : ℝ) ^ b := zpow_le_zpow_right₀ (by norm_num) hab
      have hc : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ b) := hx
      have hnext : (3 : ℝ) ^ (b + 1) = ((3 : ℝ) ^ b) * 3 := by
        rw [zpow_add₀ (by norm_num), zpow_one]
      intro y hy i hi
      have hx' := hc i hi
      have hy' := hy i hi
      change 0 - (3 : ℝ) ^ b / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ b / 2 at hx'
      change x i - r / 2 < y i ∧ y i < x i + r / 2 at hy'
      change 0 - (3 : ℝ) ^ (b + 1) / 2 < y i ∧ y i < 0 + (3 : ℝ) ^ (b + 1) / 2
      rw [hnext]
      have hpos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      exact ⟨by linarith only [hx'.1, hy'.1, hside, hpos], by linarith only [hx'.2, hy'.2, hside, hpos]⟩
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
      ((Classical.volume_openCube_side _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)
    have hi₀ : Integrable (fun y => u.toFun (x + y)) η :=
      omission_moving_value_integrable (u.memL2.integrable one_le_two) x r (by dsimp [r]; positivity) hsub
    have hiᵢ (i : Fin d) : Integrable (fun y => p i * (uᵢ i).toFun (x + y)) η :=
      (omission_moving_value_integrable ((uᵢ i).memL2.integrable one_le_two) x r (by dsimp [r]; positivity) hsub).const_mul _
    have hiSum : Integrable (fun y => ∑ i, p i * (uᵢ i).toFun (x + y)) η :=
      integrable_finsetSum _ (fun i _ => hiᵢ i)
    rw [← omission_moving_integral_eq a x ξ.toFun]
    simp only [v, ξ, H1Function.sub_toFun, H1Function.sum_toFun, H1Function.smul_toFun, hv₀, hvᵢ]
    rw [integral_sub hi₀ hiSum, integral_finsetSum _ (fun i _ => hiᵢ i)]
    simp_rw [integral_const_mul]
    rfl
  · have H := ae_all_iff.2 hgvᵢ
    filter_upwards [hgv₀, H] with x hx hxᵢ
    simp only [v, H1Function.sub_grad, H1Function.sum_grad, H1Function.smul_grad, hx, hxᵢ]

end SpontaneousStochasticity.Omit
