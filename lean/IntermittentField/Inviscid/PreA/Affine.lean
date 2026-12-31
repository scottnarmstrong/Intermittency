module

public import IntermittentField.Inviscid.PreA.Parameters
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Measurability.Cutoff
import SpontaneousStochasticity.Exits3.ABKComparison
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Basic.Homogeneity

/-! # The affine solution bounds in Lemma 7.1(i) -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.Section5.Provider
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

private theorem affine_lift {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hD : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ (u : H1Function U) (w : H10Function U),
      u.toFun = (fun x ↦ vecDot ξ x + w.toH1Function.toFun x) ∧
      u.toFun =ᵐ[volume.restrict U] TwoLevel.solutionFun U hD a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict U]
        (fun x ↦ ξ + hilbertVectorL2ToVectorL2
          (ZeroTraceSobolev.gradient (solutionZeroTrace U hD a ha ξ 0)) x) ∧
      IsDivFormWeakSolutionOn a U u (fun _ ↦ 0) := by
  obtain ⟨u, ⟨w, hw⟩, hfun, hgrad, hu⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff U hD a ha ξ 0 _).1 rfl)
  refine ⟨u, w, hw, hfun, hgrad, fun φ ↦ (hu φ).trans ?_⟩
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
  rw [hx, Pi.zero_apply]

/-- The energy bound of Lemma 7.1(i), with the gradient on AZ's zero-trace carrier. -/
theorem ivpre_energy (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (ξ : Vec d) :
    let D := cube (0 : Vec d) 0
    let a := coeffField ν.1 0 ω
    let w := solutionZeroTrace D (cube_isDomain 0 0) a
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0
    let f := fun x ↦ vecNormSq (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)
    IntegrableOn f D ∧
      ν.1 * (∫ x in D, f x) ≤
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq ξ := by
  intro D a w f
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ : rotCube (1 : Mat d) 0 0 = D := compare_rotCube_one 0 0
  have hD : IsOpenBoundedConvexDomain D := hQ ▸ isOpenBoundedConvexDomain_rotCube hI 0 0
  obtain ⟨u, w₀, hw₀, -, hgrad, hu⟩ := affine_lift hD (cube_isDomain 0 0)
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ
  have hbc : ∃ v : H10Function D, v.toH1Function.toFun =ᵐ[volume.restrict D]
      fun x ↦ u.toFun x - vecDot ξ x := by
    refine ⟨w₀, Filter.Eventually.of_forall fun x ↦ ?_⟩
    simp only [hw₀, add_sub_cancel_left]
  let σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0
  have hσ : 0 < σ := (Annealed.sigmaBar _ _).2
  have hbound : Real.sqrt (volumeAverage D
        fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) ≤
      ivpre_R M ν ω * (Real.sqrt σ * vecNorm ξ) := by
    have H (v : H1Function (rotCube (1 : Mat d) 0 0))
        (hv : IsDivFormWeakSolutionOn a (rotCube 1 0 0) v (fun _ ↦ 0))
        (hb : ∃ z : H10Function (rotCube (1 : Mat d) 0 0),
          z.toH1Function.toFun =ᵐ[volume.restrict (rotCube (1 : Mat d) 0 0)]
            fun x ↦ v.toFun x - vecDot ξ x) := compare_energy_affine_le hI
      (hQ.symm ▸ coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
      hσ ξ v hv hb (t := 1 / 16) (by norm_num)
    rw [hQ] at H
    exact H u hu hbc
  have hsym : ∀ᵐ x ∂volume.restrict D, symmPart (a x) = ν.1 • (1 : Mat d) :=
    .of_forall (FirstOrder.osa_symmPart_coeffField ν.1 0 ω)
  have heq : (fun x ↦ vecNormSq (u.grad x)) =ᵐ[volume.restrict D] f :=
    hgrad.mono fun _ hx ↦ congrArg vecNormSq hx
  have hvol : (volume D).toReal = 1 := by rw [← hQ, volume_toReal_rotCube hI]; simp
  rw [compare_sqrt_energy ν.2.le hsym, volumeAverage, hvol, inv_one, one_mul,
    integral_congr_ae heq, ← Real.sqrt_mul ν.2.le] at hbound
  refine ⟨(integrableOn_vecNormSq_h1Grad u).congr heq, ?_⟩
  have hf : 0 ≤ ∫ x in D, f x := integral_nonneg fun _ ↦ vecNormSq_nonneg _
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  rw [Real.sq_sqrt (mul_nonneg ν.2.le hf), mul_pow, mul_pow, Real.sq_sqrt hσ.le,
    vecNorm_sq_eq_vecNormSq] at hsq
  simpa only [mul_left_comm, mul_assoc] using hsq

omit [NeZero d] in
private theorem abs_affine_on_unit_cube (x ξ : Vec d) (hx : x ∈ cube (0 : Vec d) 0) :
    |vecDot ξ x| ≤ (1 / 2) * Real.sqrt (d : ℝ) * vecNorm ξ := by
  have hn : ‖x‖ < (1 / 2 : ℝ) := by
    simpa only [sub_zero, zpow_zero, one_mul] using mem_cube_iff_norm_sub_lt.mp hx
  have hcoords (i : Fin d) : |x i| ≤ (1 / 2 : ℝ) :=
    (Real.norm_eq_abs (x i)) ▸ (norm_le_pi_norm x i).trans hn.le
  have hsq : vecNormSq x ≤ (d : ℝ) * (1 / 2) ^ 2 := by
    unfold vecNormSq vecDot
    calc
      _ ≤ ∑ _ : Fin d, (1 / 2 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← pow_two, ← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoords i) 2
      _ = _ := by simp
  have hxnorm : vecNorm x ≤ (1 / 2) * Real.sqrt (d : ℝ) := by
    apply (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).mp
    rw [vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [mul_comm] using hsq
  have hdot : |vecDot ξ x| ≤ vecNorm ξ * vecNorm x := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))).mp
    rw [sq_abs, mul_pow, vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
    exact sq_vecDot_le_vecNormSq_mul_vecNormSq ξ x
  rw [mul_comm (vecNorm ξ)] at hdot
  exact hdot.trans (mul_le_mul_of_nonneg_right hxnorm (vecNorm_nonneg _))

/-- The affine weak solution is essentially bounded by the maximum of the boundary datum. -/
theorem ivpre_maxPrinciple (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let D := cube (0 : Vec d) 0
    let u := TwoLevel.solutionFun D (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0
    MemLp u ⊤ (volume.restrict D) ∧
      lpNorm u ⊤ (volume.restrict D) ≤ (1 / 2) * Real.sqrt (d : ℝ) * vecNorm ξ := by
  intro D u
  let a := coeffField ν.1 0 ω
  let B := (1 / 2) * Real.sqrt (d : ℝ) * vecNorm ξ
  have hB : 0 ≤ B := mul_nonneg (by positivity) (vecNorm_nonneg _)
  have hD : IsOpenBoundedConvexDomain D := by
    rw [show D = cube (0 : Vec d) 0 from rfl, ← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) _ _
  let : IsFiniteMeasure (volumeMeasureOn D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have ha := coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
  obtain ⟨Y, w, hw, hY, -, hsol⟩ := affine_lift hD (cube_isDomain 0 0) ha ξ
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain ξ
  have hℓ (x : Vec d) : ℓ.toFun x = vecDot ξ x :=
    H1Function.affineOnIsSobolevRegularDomain_apply hD.isSobolevRegularDomain ξ x
  obtain ⟨p, hp, -⟩ := exists_h1_max_sub_const hD ℓ B
  obtain ⟨n, hn, -⟩ := exists_h1_max_sub_const hD (-ℓ) B
  let q := ℓ - p + n
  have hq (x : Vec d) : q.toFun x = ℓ.toFun x - max (ℓ.toFun x - B) 0 +
      max (-ℓ.toFun x - B) 0 := by
    simp only [q, H1Function.add_toFun, H1Function.sub_toFun, hp, hn, H1Function.neg_toFun]
  have hqb (x : Vec d) : |q.toFun x| ≤ B := by
    rw [hq]
    by_cases hhi : B ≤ ℓ.toFun x
    · rw [max_eq_left (sub_nonneg.mpr hhi), max_eq_right (by linarith only [hB, hhi])]
      rw [show ℓ.toFun x - (ℓ.toFun x - B) + 0 = B by ring, abs_of_nonneg hB]
    · by_cases hlo : ℓ.toFun x ≤ -B
      · rw [max_eq_right (by linarith only [not_le.mp hhi]),
          max_eq_left (by linarith only [hlo])]
        rw [show ℓ.toFun x - 0 + (-ℓ.toFun x - B) = -B by ring, abs_neg, abs_of_nonneg hB]
      · rw [max_eq_right (by linarith only [not_le.mp hhi]),
          max_eq_right (by linarith only [not_le.mp hlo]), sub_zero, add_zero]
        exact abs_le.2 ⟨(not_le.mp hlo).le, (not_le.mp hhi).le⟩
  have hmatch := memH10_of_ae_eq_h10 hD (Y - q) w (by
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hx
    have h : -B ≤ vecDot ξ x ∧ vecDot ξ x ≤ B := abs_le.mp (abs_affine_on_unit_cube x ξ hx)
    simp only [H1Function.sub_toFun, hw, hq, hℓ, max_eq_right (sub_nonpos.mpr h.2),
      max_eq_right (show -vecDot ξ x - B ≤ 0 by linarith only [h.1]),
      sub_zero, add_zero, add_sub_cancel_left])
  rw [H1Function.sub_toFun] at hmatch
  have hs := FirstOrder.osa_symmPart_coeffField ν.1 0 ω
  have hc : ContinuousOn (fun y ↦ a y - ν.1 • (1 : Mat d)) (closure D) :=
    ((continuous_coeffField ν.1 0 ω).sub continuous_const).continuousOn
  have hmax := ae_abs_le_of_isScalarForcedWeakSolution_zero hD ν.2
    (isEllipticFieldOn_domainEllipticUpper hD ν.2 hs hc)
    (isScalarForcedWeakSolution_zero_of_isDivFormWeakSolutionOn hsol) hmatch hqb
  have hb : ∀ᵐ x ∂volume.restrict D, ‖u x‖ ≤ B := by
    filter_upwards [hmax, hY] with x hx hy
    change Y.toFun x = u x at hy
    rwa [Real.norm_eq_abs, ← hy]
  have hm : MemLp u ⊤ (volume.restrict D) := memLp_top_of_bound (Y.memL2.aestronglyMeasurable.congr hY) B hb
  refine ⟨hm, ?_⟩
  change lpNorm u ⊤ (volume.restrict D) ≤ B
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hm.aestronglyMeasurable, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)

end IntermittentField
