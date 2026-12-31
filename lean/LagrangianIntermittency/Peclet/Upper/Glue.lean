module

public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.pointwiseGradMoment
public import LagrangianIntermittency.Peclet.Upper.Unit
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Dimension.Sphere
import LagrangianIntermittency.Peclet.Upper.Meas
import LagrangianIntermittency.Peclet.Upper.Pathwise

/-!
# From unit directions to `G_p(m)` (Theorem 3.13, Step 4, `sections/05:93`)

For a unit vector `ξ`, `|∇u_m[ξ]| ≤ ∑ᵢ |∇u_m[eᵢ]|` almost everywhere (`lipeu_solutionGrad_norm_le`), so
`|∇u_m[ξ]|^p ≤ d^{p-1} ∑ᵢ |∇u_m[eᵢ]|^p`, and `G_p(m)` is at most `d^{p-1}` times the sum over the
coordinate directions of the expectations of `lipeu_avgGrad`. Measurable majorants `F_i` of the
`d` integrands avoid any joint measurability.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `(∑ gᵢ)^p ≤ d^{p-1} ∑ gᵢ^p`. -/
theorem lipeu_sum_rpow_le (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) {g : Fin d → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ i, g i) ^ p ≤ (d : ℝ) ^ (p - 1) * ∑ i, g i ^ p := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin d ↦ (d : ℝ)⁻¹) g
    (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, Finset.card_univ, hd0.ne']) (fun i _ ↦ hg i) hp
  rw [← Finset.mul_sum, ← Finset.mul_sum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hg i),
    Real.inv_rpow hd0.le] at h
  have e : (d : ℝ) ^ (p - 1) = (d : ℝ) ^ p * (d : ℝ)⁻¹ := by
    rw [Real.rpow_sub hd0, Real.rpow_one, div_eq_mul_inv]
  have hdp : 0 < (d : ℝ) ^ p := by positivity
  rw [e]
  calc (∑ i, g i) ^ p = (d : ℝ) ^ p * (((d : ℝ) ^ p)⁻¹ * (∑ i, g i) ^ p) := by
        field_simp
    _ ≤ (d : ℝ) ^ p * ((d : ℝ)⁻¹ * ∑ i, g i ^ p) := by gcongr
    _ = _ := by ring

theorem lipeu_aesm_solutionGrad [NeZero d] {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    AEStronglyMeasurable (solutionGrad U hU a ha ξ 0) (volume.restrict U) := by
  unfold solutionGrad
  exact aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _)

/-- For a unit `ξ`, `⨍|∇u[ξ]|^p ≤ d^{p-1} ∑ᵢ ⨍|∇u[eᵢ]|^p`, for every sample. -/
theorem lipeu_avgGrad_le (M : ABKModel d) (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) (m : ℤ)
    (ω : ℤ → ShellField d) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    lipeu_avgGrad M m p ξ ω ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) *
      ∑ i, lipeu_avgGrad M m p (Pi.single i 1) ω := by
  have := neZero_of_model M
  unfold lipeu_avgGrad
  set S := cube (0 : Vec d) (m - 2) with hS
  have hSm : S ⊆ cube (0 : Vec d) m := compare_cube_mono 0 (by omega)
  have hae : ∀ᵐ x ∂volume.restrict S, ENNReal.ofReal (vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x) ^ p) ≤
      ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ i, ENNReal.ofReal (vecNorm (solutionGrad (cube 0 m)
        (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0 x) ^ p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSm (lipeu_solutionGrad_norm_le
      (cube_isDomain 0 m) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ)] with x hx
    have hxi : ∀ i, |ξ i| ≤ 1 := fun i ↦ by
      have := PiLp.norm_apply_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) i
      rw [← hξ]
      simpa [vecNorm] using this
    set g : Fin d → ℝ := fun i ↦ vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0 x) with hg
    have hg0 : ∀ i, 0 ≤ g i := fun i ↦ vecNorm_nonneg _
    have h1 : vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x) ≤ ∑ i, g i :=
      hx.trans (Finset.sum_le_sum fun i _ ↦ by
        calc _ ≤ 1 * g i := mul_le_mul_of_nonneg_right (hxi i) (hg0 i)
          _ = g i := one_mul _)
    calc _ ≤ ENNReal.ofReal ((∑ i, g i) ^ p) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (vecNorm_nonneg _) h1 (by linarith))
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1) * ∑ i, g i ^ p) :=
          ENNReal.ofReal_le_ofReal (lipeu_sum_rpow_le hd hp hg0)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            Real.rpow_nonneg (hg0 i) _]
  have hmeas : ∀ i : Fin d, AEMeasurable (fun x ↦ ENNReal.ofReal (vecNorm (solutionGrad (cube 0 m)
      (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0 x) ^ p))
      (volume.restrict S) := fun i ↦ by
    have h1 := ((lipeu_aesm_solutionGrad (cube_isDomain 0 m)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (Pi.single i 1)).mono_measure
      (Measure.restrict_mono hSm le_rfl))
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ p)).measurable.comp_aemeasurable
        (lipeu_continuous_vecNorm.measurable.comp_aemeasurable h1.aemeasurable)))
  calc _ ≤ (volume S)⁻¹ * ∫⁻ x in S, ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ i, ENNReal.ofReal
        (vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0 x) ^ p) :=
        mul_le_mul' le_rfl (lintegral_mono_ae hae)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun i _ ↦ hmeas i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- `G_p(m) ≤ d^{p-1} · d · Y` if every unit direction has a measurable majorant of integral `≤ Y`. -/
theorem lipeu_glue (M : ABKModel d) (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) (m : ℤ) {Y : ℝ≥0∞}
    (h : ∀ e : Vec d, vecNorm e = 1 → ∃ F : (ℤ → ShellField d) → ℝ≥0∞,
      AEMeasurable F M.P.toMeasure ∧ (∀ᵐ ω ∂M.P.toMeasure, lipeu_avgGrad M m p e ω ≤ F ω) ∧
      ∫⁻ ω, F ω ∂M.P.toMeasure ≤ Y) :
    pointwiseGradMoment M p m ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * (d * Y) := by
  have : IsProbabilityMeasure (sphereProb d) := isProbabilityMeasure_sphereProb hd
  have hei : ∀ i : Fin d, vecNorm (Pi.single i (1 : ℝ) : Vec d) = 1 := fun i ↦ by
    change ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1
    simp
  choose F hFm hFa hFi using fun i : Fin d ↦ h (Pi.single i 1) (hei i)
  have hFa' : ∀ᵐ ω ∂M.P.toMeasure, ∀ i, lipeu_avgGrad M m p (Pi.single i 1) ω ≤ F i ω :=
    ae_all_iff.2 hFa
  calc pointwiseGradMoment M p m ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p - 1)) *
        ∑ i, lipeu_avgGrad M m p (Pi.single i 1) ω ∂M.P.toMeasure := by
        unfold pointwiseGradMoment
        refine lintegral_mono fun ω ↦ ?_
        refine (lintegral_mono fun ξ : USphere d ↦ lipeu_avgGrad_le M hd hp m ω (ξ := WithLp.ofLp ξ.1)
          (by simp [vecNorm])).trans
          (le_of_eq (by simp))
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ i, F i ω ∂M.P.toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hFa'] with ω hω
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hω i)
    _ = ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ i, ∫⁻ ω, F i ω ∂M.P.toMeasure := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ ↦ hFm i]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        calc ∑ i, ∫⁻ ω, F i ω ∂M.P.toMeasure ≤ ∑ _i : Fin d, Y := Finset.sum_le_sum fun i _ ↦ hFi i
          _ = d * Y := by simp

end LagrangianIntermittency
