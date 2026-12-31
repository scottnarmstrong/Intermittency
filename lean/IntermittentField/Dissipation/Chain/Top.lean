module

public import IntermittentField.Frozen.Defs.chainOscillation
import AnomalousScaling.Fresh.InnerBound.Solution
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.Moments.Variance

/-!
# Top scales of the backward chain

The zero-trace corrector is bounded by the weak maximum principle. On every
interior cube the centered normalized L² seminorm is bounded by the same
uniform bound on the solution.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

private theorem chainPath_sum_abs {d : ℕ} (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    (∑ r, |e r|) ≤ Real.sqrt d := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r : Fin d ↦ |e r|) (fun _ ↦ (1 : ℝ))
  have hnorm : (∑ r, (e r) ^ 2) = 1 := by
    have h := Book.Ch02.vecNorm_sq_eq_vecNormSq e
    rw [he, one_pow] at h
    simpa only [vecNormSq, vecDot, pow_two] using h.symm
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, hnorm, one_mul] at hsq
  exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (Nat.cast_nonneg d)).symm) (Real.sqrt_nonneg _)

theorem chainPath_oscillation_le {d : ℕ} {P : Set (Vec d)} {u : Vec d → ℝ} {C : ℝ}
    (hP : 0 < (volume P).toReal) (hu : AEMeasurable u (volume.restrict P))
    (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂volume.restrict P, |u x| ≤ C) (i : ℤ) :
    cubeOscillation P i u ≤ (3 : ℝ) ^ (-i) * C := by
  let μ : Measure (Vec d) := (volume P)⁻¹ • volume.restrict P
  have h0 := ENNReal.toReal_pos_iff.mp hP
  let _ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0.1.ne' h0.2.ne⟩
  have hAvg (v : Vec d → ℝ) : ∫ x, v x ∂μ = volumeAverage P v := by
    simp only [μ, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, volumeAverage]
  have hμu : AEMeasurable u μ :=
    (aemeasurable_smul_measure_iff (ENNReal.inv_ne_zero.mpr h0.2.ne)).mpr hu
  have hμbound : ∀ᵐ x ∂μ, u x ∈ Set.Icc (-C) C :=
    Measure.ae_smul_measure (hbound.mono fun _ hx ↦ abs_le.mp hx) _
  have hvar := variance_le_sq_of_bounded hμbound hμu
  rw [variance_eq_integral hμu, hAvg, hAvg] at hvar
  rw [cubeOscillation]
  refine mul_le_mul_of_nonneg_left (normalizedL2On_le_of_sq_le hC ?_) (by positivity)
  convert hvar using 1
  ring

/-- Uniform oscillation bound for all cubes up to the top of the backward chain. -/
theorem chainPath_top_le {d : ℕ} (M : ABKModel d) (e : Vec d) (he : Book.Ch02.vecNorm e = 1)
    (n m : ℤ) (y : Fin d → ℤ) (hy : y ∈ cellIndex d n (m - 2))
    (ω : ℤ → ShellField d) (i : ℤ) (hi : i ≤ m - 1) :
    chainOscillation M m e n y i ω ≤ (3 / 2) * Real.sqrt d * (3 : ℝ) ^ (m - i) := by
  let _ : NeZero d := neZero_of_model M
  let x := latticePt n y
  let P := cube x i
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let hu := cube_isDomain (0 : Vec d) m
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hu.2.1
  let F := TwoLevel.solutionFun U hu a ha e 0
  have hU := (compare_cube_domain (0 : Vec d) m).1
  have hx : x ∈ cube (0 : Vec d) (m - 2) := by
    rw [cube_zero_eq]
    exact hy
  have hsub : P ⊆ U :=
    (TwoLevel.chainA_cube_subset x hi).trans (LocalStability.loc_far_top_subset_child hx)
  obtain ⟨u, huF, _, hweak, w, hw⟩ := TwoLevel.exists_twoLevel_affine_h1 hU hu a ha e
  let _ : IsFiniteMeasure (volume.restrict U) := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain e
  have huw : u.toFun =ᵐ[volume.restrict U] (ℓ + w.toH1Function).toFun := by
    filter_upwards [hw] with z hz
    simp only [H1Function.add_toFun, ℓ, H1Function.affineOnIsSobolevRegularDomain_apply, hz]
    change u.toFun z = vecDot e z + (u.toFun z - vecDot e z)
    ring
  have hg := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.isOpen huw
  have htest (φ : H10Function U) :
      ∫ z in U, vecDot (matVecMul (a z) (e + w.toH1Function.grad z)) (φ.toH1Function.grad z) = 0 := by
    refine (integral_congr_ae ?_).trans ((hweak φ).trans ?_)
    · filter_upwards [hg] with z hz
      simp only [hz, H1Function.add_grad, ℓ, H1Function.affineOnIsSobolevRegularDomain_grad]
    · rw [neg_eq_zero]
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero]
  have hmax : ∀ (v : H10Function U), (∀ φ : H10Function U,
      ∫ z in U, vecDot (matVecMul (a z) (e + v.toH1Function.grad z)) (φ.toH1Function.grad z) = 0) →
      ∀ᵐ z ∂volume.restrict U, |v.toH1Function.toFun z| ≤ (∑ r, |e r|) * (3 : ℝ) ^ m := by
    dsimp only [U]
    rw [cube_zero_eq]
    intro v hv
    exact frInner_abs_le_ae M.nu_pos
      (fun z ζ ↦ vecDot_matVecMul_of_add_swap (coeffField_add_swap M.nu m ω z) ζ) hv
  have hlin (z : Vec d) (hz : z ∈ U) :
      |vecDot e z| ≤ (∑ r, |e r|) * ((3 : ℝ) ^ m / 2) := by
    have hz' : z ∈ cube (0 : Vec d) m := hz
    rw [cube_zero_eq, mem_openCubeSet_originCube_iff] at hz'
    rw [vecDot, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith only [(hz' r).1], by linarith only [(hz' r).2]⟩) (abs_nonneg _)
  let C := (3 / 2 : ℝ) * Real.sqrt d * (3 : ℝ) ^ m
  have hbound : ∀ᵐ z ∂volume.restrict U, |F z| ≤ C := by
    filter_upwards [huF, hw, hmax w htest, ae_restrict_mem hU.isOpen.measurableSet] with z hz hwz hm hzU
    change u.toFun z = F z at hz
    rw [← hz, show u.toFun z = vecDot e z + w.toH1Function.toFun z by rw [hwz]; ring]
    have h3 := zpow_pos (by norm_num : (0 : ℝ) < 3) m
    calc
      _ ≤ |vecDot e z| + |w.toH1Function.toFun z| := abs_add_le ..
      _ ≤ (∑ r, |e r|) * (3 ^ m / 2) + (∑ r, |e r|) * 3 ^ m :=
        add_le_add (hlin z hzU) hm
      _ = (∑ r, |e r|) * ((3 / 2) * 3 ^ m) := by ring
      _ ≤ Real.sqrt d * ((3 / 2) * 3 ^ m) :=
        mul_le_mul_of_nonneg_right (chainPath_sum_abs e he) (by positivity)
      _ = C := by dsimp only [C]; ring
  have hPF : AEMeasurable F (volume.restrict P) :=
    ((memLp_congr_ae huF).mp u.memL2 |>.mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable.aemeasurable
  have hP : 0 < (volume P).toReal := by
    rw [(compare_cube_domain x i).2.2.2]
    positivity
  change cubeOscillation P i F ≤ _
  refine (chainPath_oscillation_le hP hPF (by dsimp [C]; positivity)
    (ae_restrict_of_ae_restrict_of_subset hsub hbound) i).trans_eq ?_
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_neg]
  dsimp only [C]
  ring

end IntermittentField
