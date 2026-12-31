module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.Continuity
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Defs.Homogeneity
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import Homogenization.Sobolev.Truncation.MatchedTrace

/-!
# The affine solutions of a window

AZ Lemma `l.wt.basic`(b) (`sections/08-weighted.tex:57,100-101`): for `F = F(W_V, ξ, 0; a)`,
`|F - ℓ_ξ| ≤ √d 3^l |ξ|` and `𝒩_V(F;0) ≤ C_χ |ξ|`; hence `χ_V(a) ≤ √d` and
`S°_V(a) ≤ C_χ^p S*_V(a)`. Only uniform ellipticity of `a` is used.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (normalizedL2On IsDivFormWeakSolutionOn affineEval)
open Algsuperdiff.Section4.Provider.ExcessDecay (coordBox)
open scoped ENNReal Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- The weak maximum principle: a solution without forcing, with the trace of `v ≤ M`, is at most
`M`. -/
theorem ae_le_of_matched_trace [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {u v : H1Function U}
    (hsol : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) = 0)
    (hmatch : MemH10 U fun x ↦ u.toFun x - v.toFun x) {M : ℝ} (hv : ∀ x ∈ U, v.toFun x ≤ M) :
    ∀ᵐ x ∂volume.restrict U, u.toFun x ≤ M := by
  obtain ⟨φ, hφ⟩ := memH10_max_sub_matched hU u v hmatch M
  obtain ⟨m, hmfun, hmgrad⟩ := exists_h1_max_sub_const hU u M
  have hUm : MeasurableSet U := hU.isOpen.measurableSet
  have hfun : φ.toH1Function.toFun =ᵐ[volume.restrict U] m.toFun := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [hφ, hmfun]
    simp only [max_eq_right (sub_nonpos.2 (hv x hx)), sub_zero]
  have hloc : ∀ (z : H1Function U) (i : Fin d), LocallyIntegrableOn (fun x ↦ z.grad x i) U :=
    fun z i ↦ locallyIntegrableOn_of_locallyIntegrable_restrict
      ((z.gradMemL2 i).locallyIntegrable one_le_two)
  have hgrad : ∀ᵐ x ∂volume.restrict U,
      φ.toH1Function.grad x = {y | M < u.toFun y}.indicator u.grad x := by
    have hi : ∀ i, (fun x ↦ φ.toH1Function.grad x i) =ᵐ[volume.restrict U]
        fun x ↦ m.grad x i := fun i ↦ by
      refine HasWeakPartialDerivOn.ae_eq hU.isOpen (hloc _ i) (hloc _ i)
        (fun ψ hψ hc hs ↦ ?_) (m.hasWeakPartialDerivOn i)
      rw [← φ.toH1Function.hasWeakPartialDerivOn i ψ hψ hc hs]
      refine integral_congr_ae ?_
      filter_upwards [hfun] with x hx
      rw [hx]
    filter_upwards [ae_all_iff.2 hi, hmgrad] with x hx hm
    rw [← hm]
    exact funext hx
  have hzero : φ.toH1Function.grad =ᵐ[volume.restrict U] 0 := by
    obtain ⟨lam, hlam, hell⟩ := ha.2
    set G := φ.toH1Function.grad
    have hsq : Integrable (fun x ↦ vecNormSq (G x)) (volume.restrict U) := by
      simp only [vecNormSq, vecDot]
      exact integrable_finsetSum _ fun i _ ↦
        (φ.toH1Function.gradMemL2 i).integrable_mul (φ.toH1Function.gradMemL2 i)
    have haG : ∀ i, MemLp (fun x ↦ matVecMul (a x) (G x) i) 2 (volume.restrict U) := fun i ↦
      memLp_finsetSum _ fun j _ ↦ (ha.1 i j).mul (φ.toH1Function.gradMemL2 j)
    have hint : Integrable (fun x ↦ vecDot (G x) (matVecMul (a x) (G x))) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ ↦ (φ.toH1Function.gradMemL2 i).integrable_mul (haG i)
    have hE : ∫ x in U, vecDot (G x) (matVecMul (a x) (G x)) = 0 := by
      refine (integral_congr_ae ?_).trans (hsol φ)
      filter_upwards [hgrad] with x hx
      change vecDot (φ.toH1Function.grad x) (matVecMul (a x) (φ.toH1Function.grad x)) =
        vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x)
      rw [show φ.toH1Function.grad x = _ from hx, vecDot_comm]
      by_cases h : x ∈ {y | M < u.toFun y}
      · simp only [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h, vecDot, matVecMul]
    have h0 : ∫ x in U, vecNormSq (G x) = 0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hlam)
        (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
      rw [← integral_const_mul, ← hE]
      exact integral_mono_ae (hsq.const_mul lam) hint (hell.mono fun x hx ↦ hx (G x))
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ vecNormSq_nonneg _) hsq).1 h0]
      with x hx
    exact dotProduct_self_eq_zero.1 hx
  obtain ⟨C, -, hC⟩ := Model.exists_poincare_zeroTraceSobolev hU.isOpen
    hU.isBoundedDomain.isBounded
  have hG0 : φ.toH1Function.gradToHilbertVectorL2 = 0 := by
    refine Lp.ext ?_
    filter_upwards [φ.toH1Function.coeFn_gradToHilbertVectorL2, hzero,
      Lp.coeFn_zero (HilbertVec d) 2 (volume.restrict U)] with x h1 h2 h3
    rw [h1, h3]
    simp [hilbertifyVecField, h2]
  have hφ0 : ZeroTraceSobolev.toL2 (ZeroTraceSobolev.ofH10Function φ) = 0 := by
    have h := hC (ZeroTraceSobolev.ofH10Function φ)
    rw [ZeroTraceSobolev.gradient_ofH10Function, hG0, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  rw [ZeroTraceSobolev.toL2_ofH10Function] at hφ0
  filter_upwards [φ.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volume.restrict U),
    ae_restrict_mem hUm] with x h1 h2 hx
  rw [hφ0, h2, hφ] at h1
  simp only [Pi.zero_apply, max_eq_right (sub_nonpos.2 (hv x hx)), sub_zero] at h1
  exact sub_nonpos.1 ((le_max_left _ _).trans h1.symm.le)

/-- **`l.wt.basic`(b), the pointwise bound**: `|F - ℓ_ξ| ≤ √d 3^l |ξ|` on `W_V`. -/
theorem ae_abs_solutionZeroTrace_le [NeZero d] (V : Window d) {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) (ξ : Vec d) :
    ∀ᵐ y ∂volume.restrict V.carrier,
      |ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier (isDomain_window V) a ha ξ 0) y| ≤
        √d * (3 : ℝ) ^ V.scale * vecNorm ξ := by
  have hdom := isDomain_window V
  have hconv : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  have : IsFiniteMeasure (volumeMeasureOn V.carrier) :=
    hconv.isBoundedDomain.isFiniteMeasure_restrict_volume
  set w := solutionZeroTrace V.carrier hdom a ha ξ 0
  obtain ⟨u, ⟨ψ, hψ⟩, hufun, -, husol⟩ := exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff _ hdom a ha ξ 0 w).1 rfl)
  set v := H1Function.affineOnIsSobolevRegularDomain hconv.isSobolevRegularDomain ξ
  have hv : v.toFun = vecDot ξ := funext fun x ↦
    H1Function.affineOnIsSobolevRegularDomain_apply hconv.isSobolevRegularDomain ξ x
  have hsol : ∀ φ : H10Function V.carrier,
      ∫ x in V.carrier, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) = 0 := by
    intro φ
    rw [husol φ, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V.carrier)] with x hx
    rw [hx]
    simp [vecDot]
  have hmatch : MemH10 V.carrier fun x ↦ u.toFun x - v.toFun x := by
    refine ⟨ψ, funext fun x ↦ ?_⟩
    rw [hψ, hv]
    exact (add_sub_cancel_left _ _).symm
  -- the extrema of `ℓ_ξ` on `W_V`
  set η := matVecMul (matTranspose (V.rot : Mat d)) ξ with hη
  set m := vecDot ξ (matVecMul (V.rot : Mat d) V.centre)
  set D := (∑ i, |η i|) * ((3 : ℝ) ^ V.scale / 2) with hD
  have hℓ : ∀ y ∈ V.carrier, |vecDot ξ y - m| ≤ D := by
    rintro y ⟨x, hx, rfl⟩
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hx
    have h : vecDot ξ (matVecMul (V.rot : Mat d) x) - m = ∑ i, η i * (x i - V.centre i) := by
      have h' : vecDot ξ (matVecMul (V.rot : Mat d) (x - V.centre)) =
          vecDot η (x - V.centre) := by
        rw [← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem V.rot.2) ξ,
          matVecMul_transpose_matVecMul V.rot.2, ← hη]
      rw [show matVecMul (V.rot : Mat d) (x - V.centre) = matVecMul (V.rot : Mat d) x -
        matVecMul (V.rot : Mat d) V.centre from Matrix.mulVec_sub _ _ _] at h'
      exact (dotProduct_sub ξ _ _).symm.trans h'
    rw [h, hD, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (abs_nonneg _)
    have := hx i
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at this
    constructor <;> linarith only [this.1, this.2]
  have hup := ae_le_of_matched_trace hconv ha hsol hmatch (M := m + D) fun y hy ↦ by
    rw [hv]
    linarith only [(abs_le.1 (hℓ y hy)).2]
  have hlo := ae_le_of_matched_trace hconv ha (u := -u) (v := -v) (M := -(m - D))
    (fun φ ↦ by
      have h : ∀ x, vecDot (matVecMul (a x) ((-u).grad x)) (φ.toH1Function.grad x) =
          -vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := fun x ↦ by
        rw [H1Function.neg_grad, matVecMul_neg, vecDot_neg_left]
      simp only [h, integral_neg, hsol φ, neg_zero])
    (by
      obtain ⟨χ, hχ⟩ := hmatch
      refine ⟨-χ, funext fun x ↦ ?_⟩
      change ((-1 : ℝ) • χ.toH1Function).toFun x = (-u).toFun x - (-v).toFun x
      simp only [H1Function.smul_toFun, H1Function.neg_toFun, congrFun hχ x]
      ring)
    fun y hy ↦ by
      simp only [H1Function.neg_toFun, hv]
      linarith only [(abs_le.1 (hℓ y hy)).1]
  have hsum : ∑ i, |η i| ≤ √d * vecNorm ξ := by
    have hnorm : vecNorm η = vecNorm ξ :=
      vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem V.rot.2) ξ
    rw [← hnorm, ← Real.sqrt_sq (vecNorm_nonneg η), vecNorm_sq_eq_vecNormSq,
      ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i ↦ |η i|)).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq])
  filter_upwards [hup, hlo, hufun, ae_restrict_mem hdom.1.measurableSet] with y h1 h2 h3 hy
  simp only [H1Function.neg_toFun] at h2
  have h4 := abs_le.1 (hℓ y hy)
  have h5 : |ZeroTraceSobolev.toL2 w y| ≤ 2 * D :=
    abs_le.2 ⟨by linarith only [h2, h3, h4.2], by linarith only [h1, h3, h4.1]⟩
  refine h5.trans ?_
  have h6 := mul_le_mul_of_nonneg_right hsum (zpow_pos three_pos V.scale (G₀ := ℝ)).le
  rw [hD]
  linarith only [h6]

/-- `‖ℓ_ξ - ℓ_ξ(Rx)‖_{L̲²(W_V)} = 12^{-1/2} 3^l |ξ|`. -/
private theorem normalizedL2On_window_affine (V : Window d) (ξ : Vec d) :
    normalizedL2On V.carrier
        (fun y ↦ vecDot ξ y - vecDot ξ (matVecMul (V.rot : Mat d) V.centre)) =
      (√12)⁻¹ * (3 : ℝ) ^ V.scale * vecNorm ξ := by
  set η := matVecMul (matTranspose (V.rot : Mat d)) ξ with hη
  have h3 : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
  have hmp := measurePreserving_cubeMotion V.rot.2 V.centre
    (cube_zero_eq_preimage_rotCube V.rot.2 V.centre V.scale)
  have hbox : cube (0 : Vec d) V.scale =
      coordBox (fun _ ↦ -((3 : ℝ) ^ V.scale / 2)) fun _ ↦ (3 : ℝ) ^ V.scale / 2 := by
    ext x
    rw [cube, zero_vadd, mem_openCubeSet_originCube_iff,
      Algsuperdiff.Section4.Provider.ExcessDecay.mem_coordBox_iff]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have havg : ∀ f : Vec d → ℝ, Continuous f → volumeAverage V.carrier f =
      volumeAverage (cube (0 : Vec d) V.scale)
        fun z ↦ f (matVecMul (V.rot : Mat d) (z + V.centre)) := fun f hf ↦ by
    have hvol : volume (cube (0 : Vec d) V.scale) =
        volume (rotCube (V.rot : Mat d) V.centre V.scale) := by
      have h := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
      simp only [Set.preimage_univ, Measure.restrict_apply_univ] at h
      exact h
    have hint : (∫ x in rotCube (V.rot : Mat d) V.centre V.scale, f x) =
        ∫ z in cube (0 : Vec d) V.scale, f (matVecMul (V.rot : Mat d) (z + V.centre)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
    change volumeAverage (rotCube (V.rot : Mat d) V.centre V.scale) f = _
    rw [volumeAverage, volumeAverage, hvol, hint]
  have hpull : ∀ z, vecDot ξ (matVecMul (V.rot : Mat d) (z + V.centre)) -
      vecDot ξ (matVecMul (V.rot : Mat d) V.centre) = affineEval 0 η z := fun z ↦ by
    rw [affineEval, zero_add, show matVecMul (V.rot : Mat d) (z + V.centre) =
        matVecMul (V.rot : Mat d) z + matVecMul (V.rot : Mat d) V.centre from
        Matrix.mulVec_add _ _ _,
      show ∀ v w, vecDot ξ (v + w) = vecDot ξ v + vecDot ξ w from dotProduct_add ξ,
      add_sub_cancel_right, ← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem V.rot.2) ξ,
      matVecMul_transpose_matVecMul V.rot.2, ← hη]
  have h : normalizedL2On V.carrier
      (fun y ↦ vecDot ξ y - vecDot ξ (matVecMul (V.rot : Mat d) V.centre)) =
        normalizedL2On (cube (0 : Vec d) V.scale) (affineEval 0 η) := by
    have hc : Continuous fun y : Vec d ↦ vecDot ξ y :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    unfold normalizedL2On
    rw [havg _ (by fun_prop)]
    simp only [hpull]
  have hnorm : vecNorm η = vecNorm ξ :=
    vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem V.rot.2) ξ
  rw [h, hbox, Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_coordBox_affineEval
    (fun _ ↦ by linarith only [h3])]
  have hc : affineEval 0 η (Algsuperdiff.Section4.Provider.ExcessDecay.boxCenter
      (fun _ ↦ -((3 : ℝ) ^ V.scale / 2)) fun _ ↦ (3 : ℝ) ^ V.scale / 2) = 0 := by
    rw [affineEval, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Algsuperdiff.Section4.Provider.ExcessDecay.boxCenter_apply]
    ring
  rw [hc, ← hnorm]
  have hsum : (0 : ℝ) ^ 2 + ∑ i, η i ^ 2 *
      (((3 : ℝ) ^ V.scale / 2 - -((3 : ℝ) ^ V.scale / 2)) ^ 2 / 12) =
        ((3 : ℝ) ^ V.scale * vecNorm η) ^ 2 / 12 := by
    rw [mul_pow, vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot, Finset.mul_sum, Finset.sum_div,
      zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg h3.le (vecNorm_nonneg _))]
  ring

/-- **`l.wt.basic`(b), the size**: `𝒩_V(F;0) ≤ C_χ |ξ|`, for any representative `f` of `F`. -/
theorem normalizedSize_solution_le [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) (V : Window d)
    {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) (ξ : Vec d) {f : Vec d → ℝ}
    (hf : f =ᵐ[volume.restrict V.carrier] fun y ↦ vecDot ξ y +
      ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier (isDomain_window V) a ha ξ 0) y) :
    normalizedSize σbar Cδ V.scale V.carrier f (fun _ ↦ 0) ≤
      ENNReal.ofReal (chiConstant d * vecNorm ξ) := by
  have hdom := isDomain_window V
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  have hvol : 0 < (volume V.carrier).toReal := ENNReal.toReal_pos
    (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
  have h3 : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
  set w := ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier hdom a ha ξ 0) with hw
  set m := vecDot ξ (matVecMul (V.rot : Mat d) V.centre)
  have hℓc : Continuous fun y : Vec d ↦ vecDot ξ y - m :=
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).sub
      continuous_const
  have hℓ : MemLp (fun y ↦ vecDot ξ y - m) 2 (volume.restrict V.carrier) := by
    obtain ⟨C, hC⟩ := hdom.2.1.isCompact_closure.exists_bound_of_continuousOn hℓc.continuousOn
    exact MemLp.of_bound hℓc.aestronglyMeasurable C
      ((ae_restrict_mem hdom.1.measurableSet).mono fun x hx ↦ hC x (subset_closure hx))
  have hwL : MemLp (fun y ↦ w y) 2 (volume.restrict V.carrier) := Lp.memLp w
  have hsum : MemLp (fun y ↦ vecDot ξ y - m + w y) 2 (volume.restrict V.carrier) := hℓ.add hwL
  have hfm : (fun y ↦ f y - m) =ᵐ[volume.restrict V.carrier] fun y ↦ vecDot ξ y - m + w y := by
    filter_upwards [hf] with y hy
    rw [hy]
    ring
  have hfL : MemLp f 2 (volume.restrict V.carrier) := by
    refine ((hsum.add (memLp_const m)).ae_eq ?_)
    filter_upwards [hfm] with y hy
    rw [Pi.add_apply, ← hy, sub_add_cancel]
  have hwle : normalizedL2On V.carrier (fun y ↦ w y) ≤
      √d * (3 : ℝ) ^ V.scale * vecNorm ξ := by
    have hM : 0 ≤ √d * (3 : ℝ) ^ V.scale * vecNorm ξ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h3.le) (vecNorm_nonneg _)
    refine Algsuperdiff.Section4.Support.normalizedL2On_le_of_sq_le hM ?_
    have h : ∫ y in V.carrier, w y ^ 2 ≤
        ∫ _ in V.carrier, (√d * (3 : ℝ) ^ V.scale * vecNorm ξ) ^ 2 := by
      refine integral_mono_ae hwL.integrable_sq (integrable_const _) ?_
      filter_upwards [ae_abs_solutionZeroTrace_le V ha ξ] with y hy
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [setIntegral_const, measureReal_def, smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hvol.le)).trans_eq
      (inv_mul_cancel_left₀ hvol.ne' _)
  have hosc : cubeOscillation V.carrier V.scale f ≤ chiConstant d * vecNorm ξ := by
    have h1 := Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_sub_volumeAverage_le
      hdom.1.measurableSet hvol hdom.2.1.measure_lt_top.ne (hfL.integrable one_le_two)
      hfL.integrable_sq m
    have h2 : normalizedL2On V.carrier (fun y ↦ f y - m) =
        normalizedL2On V.carrier fun y ↦ vecDot ξ y - m + w y := by
      unfold Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
      refine congrArg (fun t ↦ √((volume V.carrier).toReal⁻¹ * t)) (integral_congr_ae ?_)
      filter_upwards [hfm] with y hy
      rw [hy]
    have h4 := Algsuperdiff.Section4.Support.normalizedL2On_add_le hℓ hwL
    rw [normalizedL2On_window_affine] at h4
    have h5 := h1.trans (h2.le.trans (h4.trans (add_le_add_right hwle _)))
    refine (mul_le_mul_of_nonneg_left h5 (zpow_nonneg (by norm_num) _)).trans_eq ?_
    rw [chiConstant, zpow_neg]
    field_simp
  have hδ : sizeDelta σbar V.scale V.carrier (fun _ : Vec d ↦ (0 : Vec d)) = 0 := by
    have h : holderHalfSeminorm V.carrier (fun _ : Vec d ↦ (0 : Vec d)) = 0 := by
      refine le_antisymm (iInf₂_le_of_le _ Filter.EventuallyEq.rfl
        (iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ le_of_eq ?_)) zero_le
      simp [vecNorm]
    rw [sizeDelta, h, mul_zero]
  rw [normalizedSize, hδ, mul_zero, add_zero]
  exact ENNReal.ofReal_le_ofReal hosc

/-- `𝒞_V(∇F(W_V, ξ, 0; a)) ≤ C_χ^p S*_V(a)` for `|ξ| = 1`. -/
theorem ofReal_windowCellMoment_solutionGrad_le [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ}
    (e' : Vec d) {p : ℝ} (hp : 0 < p) {V : Window d} (hn : n + 2 ≤ V.scale) {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    ENNReal.ofReal (windowCellMoment n e' p V
        (solutionGrad V.carrier (isDomain_window V) a ha ξ 0)) ≤
      ENNReal.ofReal (chiConstant d ^ p) * maximalObservable σbar Cδ n e' p V a := by
  have hdom := isDomain_window V
  have hconv : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  obtain ⟨u, -, hufun, hugrad, husol⟩ := exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff _ hdom a ha ξ 0 _).1 rfl)
  have hadm : IsAdmissiblePair V a u fun _ ↦ 0 := by
    refine ⟨MemLp.zero, fun φ ↦ (husol φ).trans (congrArg Neg.neg (integral_congr_ae ?_))⟩
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V.carrier)] with x hx
    rw [hx, Pi.zero_apply]
  have hN := normalizedSize_solution_le σbar Cδ V ha ξ hufun
  rw [hξ, mul_one] at hN
  have hχ : 0 ≤ chiConstant d :=
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← windowCellMoment_congr_ae hn e' p
      (show u.grad =ᵐ[volume.restrict V.carrier]
        solutionGrad V.carrier hdom a ha ξ 0 from hugrad),
    ← ENNReal.ofReal_rpow_of_nonneg hχ hp.le]
  exact (ofReal_windowCellMoment_le_of_normalizedSize_ne_top e' hp hn hadm
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN)).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hN hp.le) le_rfl)

/-- **`l.wt.basic`(b)**: `S°_V(a) ≤ C_χ^p S*_V(a)`. -/
theorem affineObservable_le_maximalObservable [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ}
    (e' : Vec d) {p : ℝ} (hp : 0 < p) {V : Window d} (hn : n + 2 ≤ V.scale) (a : CoeffField d) :
    affineObservable n e' p V a ≤
      ENNReal.ofReal (chiConstant d ^ p) * maximalObservable σbar Cδ n e' p V a :=
  iSup_le fun ha ↦ iSup₂_le fun _ hξ ↦
    ofReal_windowCellMoment_solutionGrad_le σbar Cδ e' hp hn ha hξ

end AnomalousScaling.Weighted
