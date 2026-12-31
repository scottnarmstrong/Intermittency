module

public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Model.Core.Model
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import AnomalousScaling.Fresh.Shell.Average
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Comparison of one-shell matrices and the trace

AZ Lemma 6.1(b), `06-fresh.tex:41–46` and `61–66`. Away from the boundary of `U`, the
difference of the one-shell matrices of `U ⊆ U'` and the trace of `Ψ_U` have the mean value
property for the radial mollifier, so they are pairings with deterministic fields. For the
trace, the contribution of the forcing cancels because the shell is skew-symmetric.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Prelim.ShellLocal
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- At a point at distance at least `t` from the boundary, `Ψ_U ξ` is the representative of
the interior estimate. -/
private theorem oneShellMatrix_mulVec_eq_shellRep
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (j : ShellField d) (ξ : Vec d)
    (u : H1Function U) {B t : ℝ}
    (hu : u.grad =ᵐ[volume.restrict U] fun x ↦ (oneShellGrad hU j ξ x).toVec)
    (heq : WeakPoissonEquationOn U u (oneShellDiv U j ξ))
    (hg : Measurable (oneShellDiv U j ξ)) (hB : ∀ x, |oneShellDiv U j ξ x| ≤ B)
    (ht : 0 < t) {x : Vec d} (hx : Metric.closedBall x t ⊆ U) :
    matVecMul (oneShellMatrix hU j x) ξ = shellRep u (oneShellDiv U j ξ) t x := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hsub : Metric.ball x (t / 2) ⊆ U := fun y hy ↦ hx (Metric.mem_closedBall.2
    ((Metric.mem_ball.1 hy).le.trans (half_le_self ht.le)))
  have hae : (fun y ↦ matVecMul (oneShellMatrix hU j y) ξ) =ᵐ[volume.restrict
      (Metric.ball x (t / 2))] shellRep u (oneShellDiv U j ξ) (t / 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (oneShellMatrix_mulVec_ae hU j ξ),
      ae_restrict_of_ae_restrict_of_subset hsub hu,
      ae_restrict_of_ae (ae_shellRep_eq_grad hU.1 heq hg hB ht2),
      ae_restrict_mem measurableSet_ball] with y h1 h2 h3 hy
    rw [h1, ← h2, h3 fun z hz ↦ hx (Metric.mem_closedBall.2 ?_)]
    have h4 := dist_triangle z y x
    have h5 := Metric.mem_closedBall.1 hz
    have h6 := Metric.mem_ball.1 hy
    linarith only [h4, h5, h6]
  have h := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
    ((continuousOn_oneShellMatrix_mulVec hU j ξ).mono hsub)
    (continuous_shellRep hU.1 u hg hB ht2).continuousOn (Metric.mem_ball_self ht2)
  exact Eq.trans h (shellRep_eq_of_le hU.1 heq hg hB ht2 (half_le_self ht.le) hx).symm

omit [NeZero d] in
/-- The mollifier of scale `t` centred at `x`, in the direction `eᵢ`, as an element of
`L²(U)`. -/
private theorem exists_mollifierField {t : ℝ} (ht : 0 < t) (x : Vec d) (i : Fin d) :
    ∃ h : HilbertVectorL2 U,
      ‖h‖ ≤ √(∫ z : Vec d, shellKernel d z ^ 2) * √((t ^ d)⁻¹) ∧
      (h =ᵐ[volume.restrict U] fun y ↦
        HilbertVec.ofVec (((t ^ d)⁻¹ * shellKernel d (t⁻¹ • (y - x))) • basisVec i)) := by
  let κ (y : Vec d) := (t ^ d)⁻¹ * shellKernel d (t⁻¹ • (y - x))
  have hc : Continuous κ :=
    continuous_const.mul (contDiff_shellKernel.continuous.comp (by fun_prop))
  have hs : HasCompactSupport κ := by
    refine HasCompactSupport.intro (isCompact_closedBall x t) fun y hy ↦ ?_
    by_contra hne
    exact hy (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall ht
      (mem_euclideanBall_of_ne_zero (fun _ h ↦ shellKernel_eq_zero h) ht
        (right_ne_zero_of_mul hne))))
  have he : ‖HilbertVec.ofVec (basisVec i : Vec d)‖ = 1 := by
    rw [← euclideanNorm_eq_norm_ofVec]
    refine (sq_eq_sq₀ (euclideanNorm_nonneg _) zero_le_one).1 ?_
    rw [euclideanNorm_sq, one_pow]
    simp [vecNormSq, vecDot, basisVec_apply]
  have hmem : MemLp (fun y ↦ κ y • HilbertVec.ofVec (basisVec i : Vec d)) 2 (volume.restrict U) :=
    ((hc.smul continuous_const).memLp_of_hasCompactSupport hs.smul_right).restrict U
  refine ⟨hmem.toLp _, ?_, hmem.coeFn_toLp.trans
    (.of_forall fun y ↦ ((HilbertVec.ofVecL d).map_smul (κ y) (basisVec i)).symm)⟩
  have hint : Integrable fun y ↦ κ y ^ 2 :=
    (hc.memLp_of_hasCompactSupport (p := 2) hs).integrable_sq
  have hK : ∫ y, κ y ^ 2 = (t ^ d)⁻¹ * ∫ z, shellKernel d z ^ 2 := by
    simp only [κ, mul_pow]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun y ↦ shellKernel d (t⁻¹ • y) ^ 2) x,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun z ↦ shellKernel d z ^ 2) ht.le,
      Module.finrank_fin_fun, smul_eq_mul]
    field_simp
  have hn : ‖hmem.toLp _‖ ^ 2 ≤ (t ^ d)⁻¹ * ∫ z, shellKernel d z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hK]
    have h : ∫ y in U, κ y ^ 2 ≤ ∫ y, κ y ^ 2 :=
      setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)
    refine le_of_eq_of_le (integral_congr_ae ?_) h
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), mul_comm]
  exact Real.le_sqrt_of_sq_le hn

/-- The mollification of `∂ᵢ` is the pairing with the mollifier field. -/
private theorem scaleAvg_gradExt_eq_inner (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (ξ : Vec d) (u : H1Function U)
    (hu : u.grad =ᵐ[volume.restrict U] fun x ↦ (oneShellGrad hU j ξ x).toVec)
    {t : ℝ} {x : Vec d} {i : Fin d} {h : HilbertVectorL2 U}
    (hh : h =ᵐ[volume.restrict U] fun y ↦
      HilbertVec.ofVec (((t ^ d)⁻¹ * shellKernel d (t⁻¹ • (y - x))) • basisVec i)) :
    scaleAvg (shellKernel d) (gradExt u i) t x = ⟪h, oneShellGrad hU j ξ⟫ := by
  rw [scaleAvg, L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    fun y hy ↦ by rw [gradExt, Set.indicator_of_notMem hy, mul_zero]]
  refine integral_congr_ae ?_
  filter_upwards [hu, hh, ae_restrict_mem hU.1.measurableSet] with y h1 h2 hy
  rw [h2, HilbertVec.inner_def, HilbertVec.toVec_ofVec, ← h1, gradExt, Set.indicator_of_mem hy]
  simp [vecDot, basisVec_apply]

omit [NeZero d] in
/-- The forcing terms of the trace cancel, by the skew symmetry of the shell. -/
private theorem sum_scaleAvg_forceKernel_eq_zero (j : ShellField d) {t : ℝ} (ht : 0 < t)
    {x : Vec d} (hx : Metric.closedBall x t ⊆ U) :
    ∑ l, scaleAvg (forceKernel d l) (oneShellDiv U j (basisVec l)) t x = 0 := by
  let φ (y : Vec d) := shellPrimitive d (t⁻¹ • (y - x))
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_shellPrimitive.comp ((contDiff_id.sub contDiff_const).const_smul t⁻¹)
  have hsupp : Function.support φ ⊆ Metric.closedBall x t := fun y hy ↦
    Metric.ball_subset_closedBall (euclideanBall_subset_metricBall ht
      (mem_euclideanBall_of_ne_zero (fun _ h ↦ shellPrimitive_eq_zero h) ht hy))
  have hts : tsupport φ ⊆ Metric.closedBall x t := closure_minimal hsupp Metric.isClosed_closedBall
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport φ) hts
  have hD {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (l : Fin d) :
      ContDiff ℝ ∞ (euclideanCoordDeriv l f) := contDiff_euclideanCoordDeriv hf l
  have hchain (l : Fin d) (y : Vec d) :
      euclideanCoordDeriv l φ y = t⁻¹ * forceKernel d l (t⁻¹ • (y - x)) := by
    have h := ((contDiff_shellPrimitive (d := d)).differentiable (by simp)
      (t⁻¹ • (y - x))).hasFDerivAt.comp y (((hasFDerivAt_id y).sub_const x).const_smul t⁻¹)
    unfold euclideanCoordDeriv forceKernel euclideanCoordDeriv
    rw [show fderiv ℝ φ y = _ from h.fderiv]
    simp
  let J (i l : Fin d) (y : Vec d) := matVecMul (j y) (basisVec l) i
  have hJ (i l : Fin d) (y : Vec d) : J i l y = j y i l := by simp [J, matVecMul, basisVec_apply]
  have hJc (i l : Fin d) : ContDiff ℝ 2 (J i l) := contDiff_oneShellForcing_apply j _ i
  have hJd (i l : Fin d) : Continuous fun y ↦ fderiv ℝ (J i l) y (basisVec i) :=
    ((hJc i l).continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hdφ (i l : Fin d) : Continuous fun y ↦
      fderiv ℝ (euclideanCoordDeriv l φ) y (basisVec i) :=
    ((hD hφ l).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcl (l : Fin d) : HasCompactSupport (euclideanCoordDeriv l φ) :=
    hasCompactSupport_euclideanCoordDeriv hc l
  have hi1 (i l : Fin d) : Integrable fun y ↦
      euclideanCoordDeriv l φ y * fderiv ℝ (J i l) y (basisVec i) :=
    ((hD hφ l).continuous.mul (hJd i l)).integrable_of_hasCompactSupport (hcl l).mul_right
  have hi2 (i l : Fin d) : Integrable fun y ↦
      fderiv ℝ (euclideanCoordDeriv l φ) y (basisVec i) * J i l y :=
    ((hdφ i l).mul (hJc i l).continuous).integrable_of_hasCompactSupport
      ((hcl l).fderiv_apply ℝ (basisVec i)).mul_right
  have hibp (i l : Fin d) :
      ∫ y, euclideanCoordDeriv l φ y * fderiv ℝ (J i l) y (basisVec i) =
        -∫ y, fderiv ℝ (euclideanCoordDeriv l φ) y (basisVec i) * J i l y :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi2 i l) (hi1 i l)
      (((hD hφ l).continuous.mul (hJc i l).continuous).integrable_of_hasCompactSupport
        (hcl l).mul_right)
      (fun y _ ↦ (hD hφ l).differentiable (by simp) y)
      (fun y _ ↦ (hJc i l).differentiable two_ne_zero y)
  have hterm (l : Fin d) : scaleAvg (forceKernel d l) (oneShellDiv U j (basisVec l)) t x =
      (t ^ d)⁻¹ * t * ∑ i, ∫ y, euclideanCoordDeriv l φ y * fderiv ℝ (J i l) y (basisVec i) := by
    rw [← integral_finsetSum _ fun i _ ↦ hi1 i l, ← integral_const_mul, scaleAvg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change (t ^ d)⁻¹ * forceKernel d l (t⁻¹ • (y - x)) * oneShellDiv U j (basisVec l) y =
      (t ^ d)⁻¹ * t * ∑ i, euclideanCoordDeriv l φ y * fderiv ℝ (J i l) y (basisVec i)
    rw [← Finset.mul_sum, hchain]
    by_cases hy : y ∈ U
    · have hdiv : oneShellDiv U j (basisVec l) y = ∑ i, fderiv ℝ (J i l) y (basisVec i) :=
        Set.indicator_of_mem hy _
      rw [hdiv]
      field_simp
    · have h0 : forceKernel d l (t⁻¹ • (y - x)) = 0 := by
        by_contra hne
        exact hy (hx (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall ht
          (mem_euclideanBall_of_ne_zero (fun _ h ↦ forceKernel_eq_zero l h) ht hne))))
      simp [h0]
  have hzero : ∑ l, ∑ i, ∫ y, euclideanCoordDeriv l φ y * fderiv ℝ (J i l) y (basisVec i) = 0 := by
    simp only [hibp, Finset.sum_neg_distrib, neg_eq_zero]
    have hpt (y : Vec d) :
        ∑ l, ∑ i, fderiv ℝ (euclideanCoordDeriv l φ) y (basisVec i) * J i l y = 0 := by
      have hsym (i l : Fin d) : fderiv ℝ (euclideanCoordDeriv l φ) y (basisVec i) =
          fderiv ℝ (euclideanCoordDeriv i φ) y (basisVec l) :=
        congrFun (euclideanCoordSecondDeriv_comm_fun hφ l i) y
      set S := ∑ l, ∑ i, fderiv ℝ (euclideanCoordDeriv l φ) y (basisVec i) * J i l y with hS
      have h : S = -S := by
        conv_rhs => rw [hS, Finset.sum_comm]
        rw [hS]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsym, hJ, hJ, ShellField.skew_entry (j) y i l, mul_neg]
      linarith only [h]
    rw [Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦
        (integral_finsetSum Finset.univ fun i _ ↦ hi2 i l).symm,
      ← integral_finsetSum Finset.univ fun l _ ↦ integrable_finsetSum _ fun i _ ↦ hi2 i l]
    simp only [hpt, integral_zero]
  simp only [hterm, ← Finset.mul_sum, hzero, mul_zero]

omit [NeZero d] in
private theorem closedBall_subset_euclideanBall (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.closedBall x (ρ / ((d : ℝ) + 1)) ⊆ euclideanBall x ρ := by
  intro y hy
  set t := ρ / ((d : ℝ) + 1) with htdef
  have ht : 0 < t := div_pos hρ (by positivity)
  have hcoord (i : Fin d) : (y i - x i) ^ 2 ≤ t ^ 2 := by
    have h := (norm_le_pi_norm (y - x) i).trans (mem_closedBall_iff_norm.1 hy)
    rw [Real.norm_eq_abs, Pi.sub_apply] at h
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have h : euclideanSqDist y x ≤ d * t ^ 2 := by
    change ∑ i, (y i - x i) * (y i - x i) ≤ _
    refine (Finset.sum_le_sum (g := fun _ ↦ t ^ 2) fun i _ ↦ (sq _).symm.le.trans
      (hcoord i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine h.trans_lt ?_
  have hρt : ρ = ((d : ℝ) + 1) * t := by rw [htdef]; field_simp
  rw [hρt, mul_pow]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact mul_lt_mul_of_pos_right (by nlinarith only [hd]) (pow_pos ht 2)

/-- The entries of `Ψ_U(x)` away from the boundary, from the interior representative. -/
private theorem oneShellMatrix_apply_eq (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) {t : ℝ} (ht : 0 < t) {x : Vec d} (hx : Metric.closedBall x t ⊆ U)
    (l : Fin d) :
    ∃ u : H1Function U, (u.grad =ᵐ[volume.restrict U]
        fun y ↦ (oneShellGrad hU j (basisVec l) y).toVec) ∧
      ∀ i, oneShellMatrix hU j x i l = scaleAvg (shellKernel d) (gradExt u i) t x -
        ∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) (oneShellDiv U j (basisVec l)) s x := by
  obtain ⟨u, B, hu, heq, hg, hB⟩ := exists_oneShell_poisson hU j (basisVec l)
  refine ⟨u, hu, fun i ↦ ?_⟩
  have h := congrFun (oneShellMatrix_mulVec_eq_shellRep hU j _ u hu heq hg hB ht hx) i
  have he : matVecMul (oneShellMatrix hU j x) (basisVec l) i = oneShellMatrix hU j x i l := by
    simp [matVecMul, basisVec_apply]
  rw [he] at h
  exact h

private theorem oneShellMatrix_sub_apply_eq {U' : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hU' : IsOpen U' ∧ Bornology.IsBounded U' ∧ U'.Nonempty) (j : ShellField d) {t : ℝ}
    (ht : 0 < t) {x : Vec d} (hbt : Metric.closedBall x t ⊆ U)
    (hbt' : Metric.closedBall x t ⊆ U') (i l : Fin d) {h : HilbertVectorL2 U}
    {h' : HilbertVectorL2 U'}
    (hh : h =ᵐ[volume.restrict U] fun y ↦
      HilbertVec.ofVec (((t ^ d)⁻¹ * shellKernel d (t⁻¹ • (y - x))) • basisVec i))
    (hh' : h' =ᵐ[volume.restrict U'] fun y ↦
      HilbertVec.ofVec (((t ^ d)⁻¹ * shellKernel d (t⁻¹ • (y - x))) • basisVec i)) :
    (oneShellMatrix hU j x - oneShellMatrix hU' j x) i l =
      ⟪h, oneShellGrad hU j (basisVec l)⟫ - ⟪h', oneShellGrad hU' j (basisVec l)⟫ := by
  obtain ⟨u, hu, h1⟩ := oneShellMatrix_apply_eq hU j ht hbt l
  obtain ⟨u', hu', h2⟩ := oneShellMatrix_apply_eq hU' j ht hbt' l
  have hforce : (∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) (oneShellDiv U j (basisVec l)) s x)
      = ∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) (oneShellDiv U' j (basisVec l)) s x := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht.le] at hs
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases h0 : forceKernel d i (s⁻¹ • (y - x)) = 0
    · simp [h0]
    have hy : y ∈ Metric.closedBall x t := Metric.closedBall_subset_closedBall hs.2
      (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall hs.1
        (mem_euclideanBall_of_ne_zero (fun _ h ↦ forceKernel_eq_zero i h) hs.1 h0)))
    simp only [oneShellDiv, Set.indicator_of_mem (hbt hy), Set.indicator_of_mem (hbt' hy)]
  rw [Matrix.sub_apply, h1, h2, hforce, sub_sub_sub_cancel_right,
    scaleAvg_gradExt_eq_inner hU j _ u hu hh, scaleAvg_gradExt_eq_inner hU' j _ u' hu' hh']

private theorem trace_oneShellMatrix_eq (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) {t : ℝ} (ht : 0 < t) {x : Vec d} (hbt : Metric.closedBall x t ⊆ U)
    {h : Fin d → HilbertVectorL2 U}
    (hh : ∀ i, h i =ᵐ[volume.restrict U] fun y ↦
      HilbertVec.ofVec (((t ^ d)⁻¹ * shellKernel d (t⁻¹ • (y - x))) • basisVec i)) :
    Matrix.trace (oneShellMatrix hU j x) = ∑ l, ⟪h l, oneShellGrad hU j (basisVec l)⟫ := by
  choose u hu h1 using fun l ↦ oneShellMatrix_apply_eq hU j ht hbt l
  have hint (l : Fin d) : IntervalIntegrable
      (fun s ↦ scaleAvg (forceKernel d l) (oneShellDiv U j (basisVec l)) s x) volume 0 t := by
    obtain ⟨_, B, _, _, hg, hB⟩ := exists_oneShell_poisson hU j (basisVec l)
    exact intervalIntegrable_scaleAvg_forceKernel hg hB l x le_rfl ht.le
  have hzero : ∑ l, ∫ s in (0 : ℝ)..t,
      scaleAvg (forceKernel d l) (oneShellDiv U j (basisVec l)) s x = 0 := by
    rw [← intervalIntegral.integral_finsetSum fun l _ ↦ hint l]
    refine intervalIntegral.integral_zero_ae (.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht.le] at hs
    exact sum_scaleAvg_forceKernel_eq_zero j hs.1
      ((Metric.closedBall_subset_closedBall hs.2).trans hbt)
  simp only [Matrix.trace, Matrix.diag_apply, h1]
  rw [Finset.sum_sub_distrib, hzero, sub_zero]
  exact Finset.sum_congr rfl fun l _ ↦ scaleAvg_gradExt_eq_inner hU j _ (u l) (hu l) (hh l)

/-- AZ Lemma 6.1(b). -/
theorem exists_psi2Norm_oneShellMatrix_sub_trace_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (U U' : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (hU' : IsOpen U' ∧ Bornology.IsBounded U' ∧ U'.Nonempty), U ⊆ U' →
      ∀ x ∈ U, ∀ ρ : ℝ, 0 < ρ → euclideanBall x ρ ⊆ U →
      psi2Norm (fun env : ℤ → ShellField d ↦
          matrixOperatorNorm (oneShellMatrix hU (env k) x - oneShellMatrix hU' (env k) x))
          M.P.toMeasure +
        psi2Norm (fun env : ℤ → ShellField d ↦ Matrix.trace (oneShellMatrix hU (env k) x))
          M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * ((3 : ℝ) ^ k / ρ) ^ ((d : ℝ) / 2)) := by
  obtain ⟨C, hC, hpair⟩ := exists_psi2Norm_oneShellGrad_inner_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let Λ := √(∫ z : Vec d, shellKernel d z ^ 2)
  let N := √(((d : ℝ) + 1) ^ d)
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  refine ⟨(2 * (d : ℝ) ^ 2 + d) * C * (Λ * N) + 1, by positivity, ?_⟩
  intro M γ cstar hM k U U' hU hU' hUU x hx ρ hρ hball
  set a := (3 : ℝ) ^ (γ * (k : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set t := ρ / ((d : ℝ) + 1) with htdef
  have ht : 0 < t := div_pos hρ (by positivity)
  have hbt : Metric.closedBall x t ⊆ U := (closedBall_subset_euclideanBall x hρ).trans hball
  have hbt' : Metric.closedBall x t ⊆ U' := hbt.trans hUU
  set b := (3 : ℝ) ^ ((k : ℝ) * d / 2)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  set P := C * a * b * (Λ * √((t ^ d)⁻¹)) with hP
  have hP0 : 0 ≤ P := by positivity
  -- one pairing with the mollifier field
  have hbound (V : Set (Vec d)) (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
      (h : HilbertVectorL2 V) (hh : ‖h‖ ≤ Λ * √((t ^ d)⁻¹)) (l : Fin d) :
      psi2Norm (fun env : ℤ → ShellField d ↦ ⟪h, oneShellGrad hV (env k) (basisVec l)⟫)
        M.P.toMeasure ≤ ENNReal.ofReal P := by
    have hl : vecNorm (basisVec l : Vec d) = 1 := by
      refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1 ?_
      rw [vecNorm_sq_eq_vecNormSq, one_pow]
      simp [vecNormSq, vecDot, basisVec_apply]
    refine (hpair M γ cstar hM k V hV h _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hl, one_mul]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hmeas (V : Set (Vec d)) (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
      (h : HilbertVectorL2 V) (l : Fin d) :
      Measurable fun env : ℤ → ShellField d ↦ ⟪h, oneShellGrad hV (env k) (basisVec l)⟫ :=
    (measurable_oneShellGrad_inner hV h _).comp (ShellField.measurable_shellCoordinate k)
  choose h hhn hh using fun i : Fin d ↦ exists_mollifierField (U := U) ht x i
  choose h' hhn' hh' using fun i : Fin d ↦ exists_mollifierField (U := U') ht x i
  have hdiff (j : ShellField d) (i l : Fin d) :
      (oneShellMatrix hU j x - oneShellMatrix hU' j x) i l =
        ⟪h i, oneShellGrad hU j (basisVec l)⟫ - ⟪h' i, oneShellGrad hU' j (basisVec l)⟫ :=
    oneShellMatrix_sub_apply_eq hU hU' j ht hbt hbt' i l (hh i) (hh' i)
  have htrace (j : ShellField d) : Matrix.trace (oneShellMatrix hU j x) =
      ∑ l, ⟪h l, oneShellGrad hU j (basisVec l)⟫ :=
    trace_oneShellMatrix_eq hU j ht hbt hh
  have hA : psi2Norm (fun env : ℤ → ShellField d ↦
      matrixOperatorNorm (oneShellMatrix hU (env k) x - oneShellMatrix hU' (env k) x))
      M.P.toMeasure ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * (2 * P)) := by
    refine psi2Norm_matrixOperatorNorm_le (fun i l ↦ ?_) fun i l ↦ ?_
    · simp only [hdiff]
      exact (hmeas U hU (h i) l).sub (hmeas U' hU' (h' i) l)
    · simp only [hdiff]
      have hs := psi2Norm_add_le (μ := M.P.toMeasure)
        (X := fun env : ℤ → ShellField d ↦ ⟪h i, oneShellGrad hU (env k) (basisVec l)⟫)
        (Y := fun env : ℤ → ShellField d ↦ -⟪h' i, oneShellGrad hU' (env k) (basisVec l)⟫)
        (hmeas U hU (h i) l).aestronglyMeasurable
      simp only [← sub_eq_add_neg] at hs
      have hneg : psi2Norm (fun env : ℤ → ShellField d ↦
          -⟪h' i, oneShellGrad hU' (env k) (basisVec l)⟫) M.P.toMeasure =
          psi2Norm (fun env : ℤ → ShellField d ↦ ⟪h' i, oneShellGrad hU' (env k) (basisVec l)⟫)
            M.P.toMeasure := psi2Norm_congr_norm_ae (.of_forall fun _ ↦ norm_neg _)
      rw [hneg] at hs
      refine hs.trans ((add_le_add (hbound U hU (h i) (hhn i) l)
        (hbound U' hU' (h' i) (hhn' i) l)).trans_eq ?_)
      rw [← ENNReal.ofReal_add hP0 hP0, two_mul]
  have hB : psi2Norm (fun env : ℤ → ShellField d ↦ Matrix.trace (oneShellMatrix hU (env k) x))
      M.P.toMeasure ≤ ENNReal.ofReal (d * P) := by
    simp only [htrace]
    refine (psi2Norm_sum_le (μ := M.P.toMeasure) Finset.univ
      (X := fun l (env : ℤ → ShellField d) ↦ ⟪h l, oneShellGrad hU (env k) (basisVec l)⟫)
      fun l _ ↦ (hmeas U hU (h l) l).aestronglyMeasurable).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal P)
      fun l _ ↦ hbound U hU (h l) (hhn l) l).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hscale : b * √((t ^ d)⁻¹) = N * ((3 : ℝ) ^ k / ρ) ^ ((d : ℝ) / 2) := by
    have hq : (t ^ d)⁻¹ = ((d : ℝ) + 1) ^ d * (ρ ^ d)⁻¹ := by
      rw [htdef, div_pow, inv_div, div_eq_mul_inv]
    have hρ2 : √((ρ ^ d)⁻¹) = (ρ ^ ((d : ℝ) / 2))⁻¹ := by
      rw [Real.sqrt_inv, ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le,
        mul_one_div]
    have h3 : ((3 : ℝ) ^ k) ^ ((d : ℝ) / 2) = b := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← mul_div_assoc]
    rw [hq, Real.sqrt_mul (by positivity), hρ2, Real.div_rpow (zpow_nonneg (by norm_num) _) hρ.le,
      h3]
    ring
  refine (add_le_add hA hB).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set R := ((3 : ℝ) ^ k / ρ) ^ ((d : ℝ) / 2)
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg (zpow_nonneg (by norm_num) _) hρ.le) _
  have hPR : P = C * (Λ * N) * (a * R) := by
    rw [hP, show C * a * b * (Λ * √((t ^ d)⁻¹)) = C * a * Λ * (b * √((t ^ d)⁻¹)) by ring, hscale]
    ring
  have h1 : (d : ℝ) ^ 2 * (2 * P) + d * P =
      (2 * (d : ℝ) ^ 2 + d) * C * (Λ * N) * (a * R) := by
    rw [hPR]
    ring
  rw [h1, mul_assoc _ a R]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg ha.le hR)

end AnomalousScaling.Fresh
