module

public import AZCondensed.Model.Series.Dirichlet
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Prelim.DirichletMap.Boundary
import DGNMStatements.DeGiorgiHolder
import HoleFillingStatements.PlanarHolder
import PDEFoundation.Measure.LpPower
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Homogenization.CoarseGraining.CoarseBounds.AeBridge

/-! The homogeneous interior estimate for the Sobolev trace component. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support Filter
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed.Maximal

variable {d : ℕ} {U : Set (Vec d)}

private def nativeH1 (u : H1Function U) : PDE.H1Function U :=
  ⟨u.toFun, u.grad, u.memL2, u.gradMemL2, u.hasWeakGradient⟩

private theorem native_homogeneous (hU : IsOpen U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {u : H1Function U}
    (hu : IsDivFormWeakSolutionOn a U u (0 : Vec d → Vec d)) :
    PDE.IsWeakDivergenceFormSolutionOn a U (nativeH1 u) 0 0 := by
  let hdata : PDE.DivergenceFormL2DataOn a U (nativeH1 u) 0 0 :=
    ⟨fun i ↦ (DirichletMap.memVectorL2_coeff_mul ha u.grad_memVectorL2).eval i,
      MemLp.zero, fun _ ↦ MemLp.zero⟩
  intro φ
  refine ⟨hdata.testable φ, ?_⟩
  let ψ := H10Function.ofContDiff hU φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have hg : φ.grad = ψ.toH1Function.grad := by rfl
  change (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) =
    (∫ x in U, (0 : ℝ) * φ x) - ∫ x in U, vecDot 0 (φ.grad x)
  simp only [hg, zero_mul, integral_zero, zero_sub]
  exact hu ψ

private theorem native_elliptic (J : ℝ) (hJ : 1 ≤ J) (A : Mat d)
    (hB : ‖HilbertVec.applyMat A‖ ≤ J)
    (hE : ∀ ζ : Vec d, J⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul A ζ)) :
    PDE.IsEllipticMatrix 1 (J ^ 4) (J • A) := by
  change Homogenization.IsEllipticMatrix 1 (J ^ 4) (J • A)
  apply (Homogenization.isEllipticMatrix_one_iff _).2
  have hp : 0 < J := zero_lt_one.trans_le hJ
  have hco (ζ : Vec d) : vecNormSq ζ ≤ vecDot ζ (matVecMul (J • A) ζ) := by
    rw [show matVecMul (J • A) ζ = J • matVecMul A ζ from Matrix.smul_mulVec .., vecDot_smul_right]
    simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      using mul_le_mul_of_nonneg_left (hE ζ) hp.le
  refine ⟨one_le_pow₀ hJ, hco, fun ζ ↦ ?_⟩
  have hmul :
      ‖HilbertVec.ofVec (matVecMul A ζ)‖ ≤ J * ‖HilbertVec.ofVec ζ‖ := by
    rw [← HilbertVec.toVec_ofVec ζ, ← HilbertVec.applyMat_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hmul 2
  rw [mul_pow, HilbertVec.norm_sq_ofVec, HilbertVec.norm_sq_ofVec] at hs
  rw [show matVecMul (J • A) ζ = J • matVecMul A ζ from Matrix.smul_mulVec .., vecNormSq_smul]
  calc
    _ ≤ J ^ 2 * (J ^ 2 * vecNormSq ζ) := mul_le_mul_of_nonneg_left hs (sq_nonneg J)
    _ = J ^ 4 * vecNormSq ζ := by ring
    _ ≤ _ := by
      rw [← show matVecMul (J • A) ζ = J • matVecMul A ζ from Matrix.smul_mulVec ..]
      exact mul_le_mul_of_nonneg_left (hco ζ) (by positivity)

private theorem native_bounded_elliptic_homogeneous (hU : IsOpen U)
    {J : ℝ} (hJ : 1 ≤ J) {a : Lp (Mat d) 2 (volumeMeasureOn U)}
    (ha : IsUniformlyElliptic U a) (haJ : a ∈ Model.dirichletStratum U J)
    {u : H1Function U} (hu : IsDivFormWeakSolutionOn a U u (0 : Vec d → Vec d)) :
    ∃ b : CoeffField d, (∀ i j, AEMeasurable (fun x ↦ b x i j) (volumeMeasureOn U)) ∧
      (∀ x ∈ U, PDE.IsEllipticMatrix 1 (J ^ 4) (b x)) ∧
      PDE.IsWeakDivergenceFormSolutionOn b U (nativeH1 u) 0 0 := by
  classical
  let c : CoeffField d := fun x ↦ J • a x
  let b := ellipticTruncate (J ^ 4) c
  have hm (i j : Fin d) : AEMeasurable (fun x ↦ c x i j) (volumeMeasureOn U) := by
    have hc : Continuous (fun A : Mat d ↦ A i j) := by fun_prop
    have hca : AEStronglyMeasurable c (volumeMeasureOn U) := (Lp.aestronglyMeasurable a).const_smul J
    exact (hc.comp_aestronglyMeasurable hca).aemeasurable
  have hcb : ∀ᵐ x ∂volumeMeasureOn U, IsEllipticMatrix 1 (J ^ 4) (c x) := by
    change ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a x)‖ ≤ J ∧
      ∀ ζ : Vec d, J⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ) at haJ
    exact haJ.mono fun x hx ↦ native_elliptic J hJ (a x) hx.1 hx.2
  have hab : b =ᵐ[volumeMeasureOn U] c := ellipticTruncate_ae_eq hcb
  have hb (i j : Fin d) : AEMeasurable (fun x ↦ b x i j) (volumeMeasureOn U) :=
    (hm i j).congr (hab.symm.mono fun _ hx ↦ congrArg (fun A : Mat d ↦ A i j) hx)
  refine ⟨b, hb, fun x _ ↦ isEllipticMatrix_ellipticTruncate (one_le_pow₀ hJ) x, ?_⟩
  apply PDE.IsWeakDivergenceFormSolutionOn.of_ae_eq_coeff (a := c) (hab := hab.symm)
  rw [PDE.DGNM.solutionOn_iff]
  intro φ
  have h := (PDE.DGNM.solutionOn_iff.mp (native_homogeneous hU ha hu)) φ
  have he (x : Vec d) :
      PDE.vecDot (PDE.matVecMul (c x) ((nativeH1 u).grad x)) (φ.grad x) =
        J * PDE.vecDot (PDE.matVecMul (a x) ((nativeH1 u).grad x)) (φ.grad x) := by
    change (J • a x).mulVec ((nativeH1 u).grad x) ⬝ᵥ φ.grad x = _
    rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    rfl
  simp only [he]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2, mul_zero]⟩

private theorem native_unit_holder (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    let B := PDE.euclideanBall (0 : Vec d) 1
    let B' := PDE.euclideanBall (0 : Vec d) (1 / 2)
    ∃ α > 0, ∃ C ≥ 0, ∀ (a : CoeffField d),
      (∀ i j, AEMeasurable (fun x ↦ a x i j) (volume.restrict B)) →
      (∀ x ∈ B, PDE.IsEllipticMatrix 1 Λ (a x)) →
      ∀ u : PDE.H1Function B, PDE.IsWeakDivergenceFormSolutionOn a B u 0 0 →
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict B'] u.toFun ∧
          PDE.EuclideanHolderSeminormLE B' v α
            (C * (eLpNorm u.toFun 2 (volume.restrict B)).toReal) := by
  by_cases hd' : 3 ≤ d
  · obtain ⟨C, hC, hreg⟩ := PDE.exists_deGiorgi_holder_constant d hd'
    obtain ⟨α, hα, _, _, hest⟩ := hreg Λ hΛ
    refine ⟨α, hα, C * Λ ^ ((d : ℝ) / 4), by positivity, ?_⟩
    intro a ham ha u hu
    obtain ⟨v, L, K, hv, hL, hK, _, hh, hbound⟩ := hest a ham ha u hu
    have hfin : ENNReal.ofReal (C * Λ ^ ((d : ℝ) / 4)) *
        eLpNorm u.toFun 2 (volume.restrict (PDE.euclideanBall 0 1)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.memL2.eLpNorm_ne_top
    have hbound' := ENNReal.toReal_mono hfin hbound
    rw [ENNReal.toReal_ofReal (add_nonneg hL hK), ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity : 0 ≤ C * Λ ^ ((d : ℝ) / 4))] at hbound'
    exact ⟨v, hv, fun x hx y hy ↦ (hh x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hL).trans hbound')
        (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _))⟩
  · have hdim : d = 2 := by omega
    subst d
    obtain ⟨C, hC, hest⟩ := PDE.exists_planarHolder_constant
    refine ⟨(C * Λ) ^ (-(1 / 2 : ℝ)), by positivity, C * Real.sqrt Λ, by positivity, ?_⟩
    intro a ham ha u hu
    obtain ⟨v, hv, L, K, hL, hh, hbound⟩ := hest Λ a ham ha u hu
    have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0 (PDE.center_mem_euclideanBall _ (by norm_num)))
    rw [← PDE.toReal_eLpNorm_two_sq_eq_integral_sq u.memL2,
      Real.sqrt_sq ENNReal.toReal_nonneg] at hbound
    exact ⟨v, hv, fun x hx y hy ↦ (hh x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hL₀).trans hbound)
        (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _))⟩

private theorem native_local_holder (hU : IsOpen U) (hd : 2 ≤ d)
    {J : ℝ} (hJ : 1 ≤ J) :
    ∃ α > 0, ∀ (z : Vec d) (r : ℝ) (_hr : 0 < r)
      (_hrU : PDE.euclideanBall z r ⊆ U),
    ∃ C ≥ 0, ∀ (a : Lp (Mat d) 2 (volumeMeasureOn U)) (_ha : IsUniformlyElliptic U a)
      (_haJ : a ∈ Model.dirichletStratum U J) (u : H1Function U),
      IsDivFormWeakSolutionOn a U u (0 : Vec d → Vec d) →
      ∃ v, v =ᵐ[volume.restrict (PDE.euclideanBall z (r / 2))] u.toFun ∧
        PDE.EuclideanHolderSeminormLE (PDE.euclideanBall z (r / 2)) v α
          (C * ‖u.toScalarL2‖) := by
  obtain ⟨α, hα, C, hC, hest⟩ := native_unit_holder hd
    (one_le_pow₀ (n := 4) hJ)
  refine ⟨α, hα, fun z r hr hrU ↦ ?_⟩
  let m := ENNReal.ofReal ((r ^ d)⁻¹) ^ ((1 : ℝ) / 2)
  refine ⟨C * m.toReal * (r⁻¹) ^ α, by positivity, fun a ha haJ u hu ↦ ?_⟩
  obtain ⟨b, hbm, hbE, hb⟩ := native_bounded_elliptic_homogeneous hU hJ ha haJ hu
  let w := PDE.DGNM.blowUp (nativeH1 u) z hr hrU
  obtain ⟨v, hv, hH⟩ := hest (PDE.DGNM.blowUpCoeff b z r)
    (PDE.DGNM.blowUpCoeff_aemeasurable hbm z hr hrU)
    (PDE.DGNM.blowUpCoeff_elliptic hbE z hr hrU) w
    (PDE.DGNM.solutionOn_blowUp hU hb z hr hrU)
  let invScale (x : Vec d) := r⁻¹ • (x - z)
  have he (x : Vec d) : invScale (r • x + z) = x := by simp [invScale, hr.ne']
  have hae : (fun x ↦ v (invScale x)) =ᵐ[volume.restrict (PDE.euclideanBall z (r / 2))] u.toFun := by
    rw [show r / 2 = r * (1 / 2) by ring]
    apply (PDE.DGNMHolder.ae_affine_ball_iff hr z (1 / 2)
      (fun x ↦ v (invScale x) = u.toFun x)).mp
    filter_upwards [hv] with x hx
    rw [he x]
    exact hx
  have hmem {x : Vec d} (hx : x ∈ PDE.euclideanBall z (r / 2)) :
      invScale x ∈ PDE.euclideanBall 0 (1 / 2) := by
    apply (PDE.DGNM.affineScale_mem_euclideanBall_iff z hr (1 / 2) _).1
    simpa only [invScale, smul_inv_smul₀ hr.ne', sub_add_cancel, mul_one_div] using hx
  have hnorm : (eLpNorm w.toFun 2 (volume.restrict (PDE.euclideanBall 0 1))).toReal ≤
      m.toReal * ‖u.toScalarL2‖ := by
    have hm := Measure.restrict_mono hrU (le_refl (volume : Measure (Vec d)))
    have hh := PDE.DGNMHolder.eLpNorm_comp_affine_ball hr z 1 u.toFun
      (by simpa only [mul_one] using u.memL2.aestronglyMeasurable.mono_measure hm)
    change (eLpNorm (fun x ↦ u.toFun (r • x + z)) 2 _).toReal ≤ _
    rw [hh, mul_one, ENNReal.toReal_mul, Lp.norm_def, eLpNorm_congr_ae u.coeFn_toScalarL2]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono u.memL2.eLpNorm_ne_top
      (eLpNorm_mono_measure u.toFun hm)) ENNReal.toReal_nonneg
  refine ⟨fun x ↦ v (invScale x), hae, fun x hx y hy ↦ ?_⟩
  have hdist : invScale x - invScale y = r⁻¹ • (x - y) := by
    change r⁻¹ • (x - z) - r⁻¹ • (y - z) = _
    rw [← smul_sub]
    congr 1
    abel
  have hinv := inv_nonneg.mpr hr.le
  calc
    _ ≤ C * (eLpNorm w.toFun 2 (volume.restrict (PDE.euclideanBall 0 1))).toReal *
        PDE.vecEuclideanNorm (invScale x - invScale y) ^ α :=
          hH _ (hmem hx) _ (hmem hy)
    _ ≤ C * (m.toReal * ‖u.toScalarL2‖) * PDE.vecEuclideanNorm (invScale x - invScale y) ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hC)
        (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _)
    _ = _ := by
      rw [hdist, PDE.vecEuclideanNorm_smul, abs_of_nonneg hinv,
        Real.mul_rpow hinv (PDE.vecEuclideanNorm_nonneg _)]
      ring

private theorem native_shrinkingAverageLimit_eqOn {B : Set (Vec d)} (hB : IsOpen B)
    {f v : Vec d → ℝ} (hv : ContinuousOn v B) (hae : v =ᵐ[volume.restrict B] f) :
    Set.EqOn (shrinkingAverageLimit f) v B := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Metric.isOpen_iff.1 hB x hx
  have hb : euclideanBall x s ⊆ B :=
    (euclideanBall_subset_metricBall hs).trans hxs
  exact shrinkingAverageLimit_eq_of_local hs (hv.mono hb)
    (ae_restrict_of_ae_restrict_of_subset hb hae)

/-- Homogeneous solutions on an ellipticity stratum have canonical
continuous representatives and strong L² convergence gives convergence
at each interior point. -/
theorem tendsto_homogeneous_point_values
    (hU : IsOpen U) (hd : 2 ≤ d) {J : ℝ} (hJ : 1 ≤ J)
    {a : Lp (Mat d) 2 (volumeMeasureOn U)}
    {b : ℕ → Lp (Mat d) 2 (volumeMeasureOn U)}
    (ha : IsUniformlyElliptic U a) (hb : ∀ k, IsUniformlyElliptic U (b k))
    (haJ : a ∈ Model.dirichletStratum U J)
    (hbJ : ∀ k, b k ∈ Model.dirichletStratum U J)
    {u : H1Function U} {v : ℕ → H1Function U}
    (hu : IsDivFormWeakSolutionOn a U u (0 : Vec d → Vec d))
    (hv : ∀ k, IsDivFormWeakSolutionOn (b k) U (v k) (0 : Vec d → Vec d))
    (hlim : Tendsto (fun k ↦ (v k).toScalarL2) atTop (𝓝 u.toScalarL2)) :
    let f := shrinkingAverageLimit u.toFun
    let F (k : ℕ) := shrinkingAverageLimit (v k).toFun
    ContinuousOn f U ∧ f =ᵐ[volume.restrict U] u.toFun ∧
      (∀ k, ContinuousOn (F k) U ∧ F k =ᵐ[volume.restrict U] (v k).toFun) ∧
      ∀ x ∈ U, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := by
  intro f F
  let w : Option ℕ → H1Function U := fun k ↦ k.elim u v
  let c : Option ℕ → Lp (Mat d) 2 (volumeMeasureOn U) := fun k ↦ k.elim a b
  have ha' (k : Option ℕ) : IsUniformlyElliptic U (c k) := k.rec ha hb
  have hJ' (k : Option ℕ) : c k ∈ Model.dirichletStratum U J := k.rec haJ hbJ
  have hw (k : Option ℕ) : IsDivFormWeakSolutionOn (c k) U (w k) (0 : Vec d → Vec d) :=
    k.rec hu hv
  obtain ⟨α, hα, hlocal⟩ := native_local_holder hU hd hJ
  have hball (x : Vec d) (hx : x ∈ U) :
      ∃ r > 0, PDE.euclideanBall x r ⊆ U := by
    obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp hU x hx
    exact ⟨r, hr, (PDE.euclideanBall_subset_supBall hr).trans hR⟩
  have hrep (k : Option ℕ) :
      ContinuousOn (shrinkingAverageLimit (w k).toFun) U ∧
        shrinkingAverageLimit (w k).toFun =ᵐ[volume.restrict U] (w k).toFun := by
    have hh := exists_continuousOn_representative_of_local hU (w k).toFun
    obtain ⟨g, hgc, hgae⟩ := hh fun x hx ↦ by
      obtain ⟨r, hr, hrU⟩ := hball x hx
      obtain ⟨C, hC, hest⟩ := hlocal x r hr hrU
      obtain ⟨g, hg, hH⟩ := hest (c k) (ha' k) (hJ' k) (w k) (hw k)
      let B := PDE.euclideanBall x (r / 2)
      have hB := PDE.isOpen_euclideanBall x (r / 2)
      have hxB := PDE.center_mem_euclideanBall x (half_pos hr)
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hB x hxB
      have hsub' := (euclideanBall_subset_metricBall hs).trans hsub
      exact ⟨s, hs, hsub'.trans (fun y hy ↦ hrU ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).2
        (((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hr)).1 hy).trans (half_lt_self hr)))), g,
        (hH.continuousOn hα (mul_nonneg hC (norm_nonneg _))).mono hsub',
        ae_restrict_of_ae_restrict_of_subset hsub' hg⟩
    have he := native_shrinkingAverageLimit_eqOn hU hgc hgae
    refine ⟨hgc.congr he, ?_⟩
    filter_upwards [hgae, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact (he hxU).trans hx
  refine ⟨(hrep none).1, (hrep none).2, fun k ↦ hrep (some k), ?_⟩
  have hm := (tendstoInMeasure_of_tendsto_Lp hlim).congr_left
    (fun k ↦ (v k).coeFn_toScalarL2.trans (hrep (some k)).2.symm)
  have hm' := hm.congr_right (u.coeFn_toScalarL2.trans (hrep none).2.symm)
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  let R := max K ‖u.toScalarL2‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_right _ _)
  have hbound (k : Option ℕ) : ‖(w k).toScalarL2‖ ≤ R := by
    cases k with
    | none => exact le_max_right _ _
    | some n => exact (hK _ ⟨n, rfl⟩).trans (le_max_left _ _)
  intro x hx
  obtain ⟨r, hr, hrU⟩ := hball x hx
  obtain ⟨C, hC, hest⟩ := hlocal x r hr hrU
  let B := PDE.euclideanBall x (r / 2)
  have hB := PDE.isOpen_euclideanBall x (r / 2)
  have hxB := PDE.center_mem_euclideanBall x (half_pos hr)
  have hBU : B ⊆ U :=
    fun y hy ↦ hrU ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).2
      (((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hr)).1 hy).trans (half_lt_self hr)))
  have hH (k : Option ℕ) :
      PDE.EuclideanHolderSeminormLE B (shrinkingAverageLimit (w k).toFun) α (C * R) := by
    obtain ⟨g, hg, hH⟩ := hest (c k) (ha' k) (hJ' k) (w k) (hw k)
    have he := native_shrinkingAverageLimit_eqOn hB (hH.continuousOn hα (by positivity)) hg
    intro x hx y hy
    rw [he hx, he hy]
    exact (hH x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound k) hC) (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _))
  apply Metric.tendsto_atTop.2
  intro ε hε
  let S := B ∩ {y : Vec d | C * R * PDE.vecEuclideanNorm (y - x) ^ α < ε / 3}
  have hS : IsOpen S := hB.inter (isOpen_lt
    (continuous_const.mul ((PDE.continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)).rpow_const (fun _ ↦ Or.inr hα.le))) continuous_const)
  have hxS : x ∈ S := by
    refine ⟨hxB, ?_⟩
    change C * R * PDE.vecEuclideanNorm (x - x) ^ α < ε / 3
    rw [sub_self, show PDE.vecEuclideanNorm (0 : Vec d) = 0 by simp [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot],
      Real.zero_rpow hα.ne', mul_zero]
    positivity
  have hpos : 0 < (volume.restrict U) S := by
    rw [Measure.restrict_apply hS.measurableSet, Set.inter_eq_left.2
      (Set.inter_subset_left.trans hBU)]
    exact hS.measure_pos volume ⟨x, hxS⟩
  have hh := tendstoInMeasure_iff_norm.1 hm' (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds hpos))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨y, hyS, hy⟩ : ∃ y ∈ S, ‖F k y - f y‖ < ε / 3 := by
    by_contra! h
    exact (not_le_of_gt (hN k hk)) (measure_mono h)
  have hf₁ := (hH none y hyS.1 x hxB).trans_lt hyS.2
  have hf₂ := (hH (some k) y hyS.1 x hxB).trans_lt hyS.2
  change |f y - f x| < ε / 3 at hf₁
  change |F k y - F k x| < ε / 3 at hf₂
  rw [Real.dist_eq]
  rw [Real.norm_eq_abs] at hy
  have htri := abs_sub_le (F k x) (F k y) (f x)
  have htri' := abs_sub_le (F k y) (f y) (f x)
  rw [abs_sub_comm (F k x) (F k y)] at htri
  linarith only [htri, htri', hf₁, hf₂, hy]

end AZCondensed.Maximal
