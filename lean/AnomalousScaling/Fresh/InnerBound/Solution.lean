module

public import AnomalousScaling.Model.Core.Solution
public import Homogenization.Sobolev.H1.Translation
import AnomalousScaling.Model.Solution.Poincare
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Homogenization.HighContrast.Coupled.WeakForm
import Homogenization.Sobolev.Truncation.Basic
import Homogenization.Sobolev.Truncation.MatchedTrace

/-!
# The solution on a cube and the maximum principle

AZ proof of Lemma `l.fr.inner` (`06-fresh.tex:224`). The solution `u = F(x + □_l, ξ, 0; a)` is
pulled back to `□_l`, where `u = ℓ_ξ + w` with `w ∈ H¹₀(□_l)`. If the symmetric part of the field
is `ν I`, the weak maximum principle gives `|w| ≤ ∑ᵢ |ξᵢ| 3^l`: the equation is tested with the
truncation of `u` above the largest boundary value, and the skew part drops out.
-/

public section

open MeasureTheory Homogenization
open DivergenceFormProcess.Form
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem frInner_cube_eq_translateSet (x : Vec d) (k : ℤ) :
    cube x k = translateSet x (openCubeSet (originCube d k)) := by
  ext y
  rw [cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]

private theorem frInner_openCube_subset {k l : ℤ} (hk : k ≤ l) :
    openCubeSet (originCube d k) ⊆ openCubeSet (originCube d l) := fun y hy ↦ by
  rw [mem_openCubeSet_originCube_iff] at hy ⊢
  have h : (3 : ℝ) ^ k ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) hk
  exact fun i ↦ ⟨by linarith only [(hy i).1, h], by linarith only [(hy i).2, h]⟩

/-- The solution `F(x + □_l, ξ, 0; a)` pulled back to `□_l`: it is `ℓ_ξ + w` with `w ∈ H¹₀(□_l)`
solving the equation with the field `a(· + x)`, and its gradient, translated back to `□_l`, is
`ξ + ∇w` almost everywhere (`06:224`). -/
theorem exists_frInner_solution_ae [NeZero d] (l : ℤ) (x : Vec d) {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (ξ : Vec d) :
    ∃ w : H10Function (openCubeSet (originCube d l)),
      (∀ φ : H10Function (openCubeSet (originCube d l)),
        ∫ y in openCubeSet (originCube d l),
          vecDot (matVecMul (a (y + x)) (ξ + w.toH1Function.grad y))
            (φ.toH1Function.grad y) = 0) ∧
      ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)),
        solutionGrad (cube x l) (cube_isDomain x l) a ha ξ 0 (y + x) =
          ξ + w.toH1Function.grad y := by
  set z := solutionZeroTrace (cube x l) (cube_isDomain x l) a ha ξ 0 with hz
  have hconv : IsOpenBoundedConvexDomain (cube x l) := by
    rw [frInner_cube_eq_translateSet]
    exact (isOpenBoundedConvexDomain_openCubeSet _).translateSet x
  obtain ⟨v, -, hv⟩ := ZeroTraceSobolev.exists_h10Function hconv z
  have hgrad : v.toH1Function.grad =ᵐ[volume.restrict (cube x l)]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)] with y h1 h2
    rw [h2, ← hv, h1]
    rfl
  have hweak : ∀ φ : H10Function (cube x l),
      ∫ y in cube x l, vecDot (matVecMul (a y) (ξ + v.toH1Function.grad y))
        (φ.toH1Function.grad y) = 0 := fun φ ↦ by
    have h := (eq_solution_iff _ (cube_isDomain x l) a ha ξ 0 z).1 hz
      (ZeroTraceSobolev.ofH10Function φ)
    have hφ : hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ))
        =ᵐ[volume.restrict (cube x l)] φ.toH1Function.grad := by
      filter_upwards [φ.toH1Function.coeFn_gradToHilbertVectorL2,
        coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2] with y h1 h2
      change hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 y = _
      rw [h2, h1]
      rfl
    have h0 : ∫ y in cube x l, vecDot ((0 : VectorL2 (cube x l)) y)
        (hilbertVectorL2ToVectorL2
          (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)) y) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x l))] with y hy
      rw [hy]
      simp [vecDot]
    rw [h0, neg_zero] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hgrad, hφ] with y h1 h2
    rw [h1, h2]
  set G := solutionGrad (cube x l) (cube_isDomain x l) a ha ξ 0 with hG
  have hae : ∀ᵐ y ∂volume.restrict (cube x l), G y = ξ + v.toH1Function.grad y := by
    filter_upwards [hgrad] with y hy
    simp only [hG, solutionGrad, ← hz, hy]
  have h : ∃ v : H10Function (cube x l),
      (∀ φ : H10Function (cube x l),
        ∫ y in cube x l, vecDot (matVecMul (a y) (ξ + v.toH1Function.grad y))
          (φ.toH1Function.grad y) = 0) ∧
      ∀ᵐ y ∂volume.restrict (cube x l), G y = ξ + v.toH1Function.grad y := ⟨v, hweak, hae⟩
  clear_value G
  rw [frInner_cube_eq_translateSet x l] at h
  obtain ⟨v, hweak, hae⟩ := h
  have hmp : MeasurePreserving (fun y : Vec d ↦ y + x)
      (volume.restrict (openCubeSet (originCube d l)))
      (volume.restrict (translateSet x (openCubeSet (originCube d l)))) :=
    measurePreserving_addRight_restrict_translateSet x _
  refine ⟨H10Function.untranslate x v, fun φ ↦ ?_, hmp.quasiMeasurePreserving.ae hae⟩
  have h := hweak (H10Function.translate φ x)
  rw [← hmp.integral_comp (measurableEmbedding_addRight x)] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) h
  simp only [H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
    H10Function.translate_toH1Function]
  exact congrArg _ (congrArg φ.toH1Function.grad (add_sub_cancel_right y x).symm)

/-- The solution `F(x + □_l, ξ, 0; a)` pulled back to `□_l`: it is `ℓ_ξ + w` with `w ∈ H¹₀(□_l)`
solving the equation with the field `a(· + x)`, and its gradient averages over the cubes
`x + □_k`, `k ≤ l`, are those of `ξ + ∇w` over `□_k`. -/
theorem exists_frInner_solution [NeZero d] (l : ℤ) (x : Vec d) {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (ξ : Vec d) :
    ∃ w : H10Function (openCubeSet (originCube d l)),
      (∀ φ : H10Function (openCubeSet (originCube d l)),
        ∫ y in openCubeSet (originCube d l),
          vecDot (matVecMul (a (y + x)) (ξ + w.toH1Function.grad y))
            (φ.toH1Function.grad y) = 0) ∧
      ∀ k ≤ l, volumeAverageVec (cube x k)
          (solutionGrad (cube x l) (cube_isDomain x l) a ha ξ 0) =
        volumeAverageVec (openCubeSet (originCube d k)) fun y ↦ ξ + w.toH1Function.grad y := by
  obtain ⟨w, hw, hae⟩ := exists_frInner_solution_ae l x ha ξ
  refine ⟨w, hw, fun k hk ↦ funext fun i ↦ ?_⟩
  have hvol : volume (cube x k) = volume (openCubeSet (originCube d k)) := measure_vadd ..
  simp only [volumeAverageVec, volumeAverage, hvol]
  rw [frInner_cube_eq_translateSet x k,
    ← (measurePreserving_addRight_restrict_translateSet x _).integral_comp
      (measurableEmbedding_addRight x)]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (frInner_openCube_subset hk) hae]
    with y hy
  rw [hy]

private theorem frInner_ae_le [NeZero d] {l : ℤ} {b : CoeffField d} {ν : ℝ} (hν : 0 < ν)
    (hb : ∀ y ζ, vecDot ζ (matVecMul (b y) ζ) = ν * vecNormSq ζ) {ξ : Vec d}
    {w : H10Function (openCubeSet (originCube d l))}
    (hw : ∀ φ : H10Function (openCubeSet (originCube d l)),
      ∫ y in openCubeSet (originCube d l),
        vecDot (matVecMul (b y) (ξ + w.toH1Function.grad y)) (φ.toH1Function.grad y) = 0)
    {c : ℝ} (hc : ∀ y ∈ openCubeSet (originCube d l), vecDot ξ y ≤ c) :
    ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)),
      vecDot ξ y + w.toH1Function.toFun y ≤ c := by
  have hconv : IsOpenBoundedConvexDomain (openCubeSet (originCube d l)) :=
    isOpenBoundedConvexDomain_openCubeSet _
  set u := affineH1 l ξ + w.toH1Function with hu
  have hufun : ∀ y, u.toFun y = vecDot ξ y + w.toH1Function.toFun y := fun y ↦ by
    rw [hu, H1Function.add_toFun, affineH1_toFun]
  have hugrad : ∀ y, u.grad y = ξ + w.toH1Function.grad y := fun y ↦ by
    rw [hu, H1Function.add_grad, affineH1_grad]
  -- the truncation `(u - c)₊` has zero trace
  have hmatch : MemH10 (openCubeSet (originCube d l)) fun y ↦ u.toFun y - (affineH1 l ξ).toFun y :=
    ⟨w, funext fun y ↦ by rw [hufun, affineH1_toFun, add_sub_cancel_left]⟩
  obtain ⟨T, hT⟩ := memH10_max_sub_matched hconv u (affineH1 l ξ) hmatch c
  obtain ⟨t, htfun, htgrad⟩ := exists_h1_max_sub_const hconv u c
  have hTt : T.toH1Function.toFun =ᵐ[volume.restrict (openCubeSet (originCube d l))] t.toFun := by
    refine ae_restrict_of_forall_mem hconv.isOpen.measurableSet fun y hy ↦ ?_
    rw [hT, htfun]
    simp only [affineH1_toFun, max_eq_right (sub_nonpos.2 (hc y hy)), sub_zero]
  have hTgrad := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hconv.isOpen hTt
  -- testing with it, the skew part drops out
  have hint : Integrable (fun y ↦ vecNormSq (T.toH1Function.grad y))
      (volume.restrict (openCubeSet (originCube d l))) := by
    simp only [vecNormSq, vecDot]
    exact integrable_finsetSum _ fun i _ ↦
      (T.toH1Function.gradMemL2 i).integrable_mul (T.toH1Function.gradMemL2 i)
  have hzero : ∫ y in openCubeSet (originCube d l), ν * vecNormSq (T.toH1Function.grad y) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hw T)
    filter_upwards [hTgrad, htgrad] with y h1 h2
    rw [h1, h2, ← hugrad, Set.indicator_apply]
    split_ifs
    · rw [vecDot_comm, hb]
    · simp [vecNormSq, vecDot]
  rw [integral_const_mul, mul_eq_zero, or_iff_right hν.ne',
    integral_eq_zero_iff_of_nonneg (fun y ↦ vecNormSq_nonneg _) hint] at hzero
  -- hence it vanishes
  have hg : T.toH1Function.gradToHilbertVectorL2 = 0 := by
    refine Lp.ext ?_
    filter_upwards [T.toH1Function.coeFn_gradToHilbertVectorL2, hzero,
      Lp.coeFn_zero (HilbertVec d) 2 (volumeMeasureOn (openCubeSet (originCube d l)))]
      with y h1 h2 h3
    have h2' : ∑ i, T.toH1Function.grad y i * T.toH1Function.grad y i = 0 := h2
    have h4 : T.toH1Function.grad y = 0 := funext fun i ↦ mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg
        (T.toH1Function.grad y j)).1 h2' i (Finset.mem_univ i))
    rw [h1, h3]
    change HilbertVec.ofVec (T.toH1Function.grad y) = 0
    rw [h4]
    rfl
  obtain ⟨C, -, hP⟩ := Model.exists_poincare_zeroTraceSobolev
    (U := openCubeSet (originCube d l)) hconv.isOpen (isBounded_openCubeSet _)
  have hT0 : T.toH1Function.toScalarL2 = 0 := by
    have h := hP (ZeroTraceSobolev.ofH10Function T)
    rw [show ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function T) =
      T.toH1Function.gradToHilbertVectorL2 from rfl, hg, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hTzero : ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)),
      T.toH1Function.toFun y = 0 := by
    have h1 := T.toH1Function.coeFn_toScalarL2
    rw [hT0] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volumeMeasureOn (openCubeSet (originCube d l)))]
      with y h2 h3
    rw [← h2, h3, Pi.zero_apply]
  filter_upwards [hTt, hTzero] with y h1 h2
  rw [h2, htfun] at h1
  have h1' : (0 : ℝ) = max (u.toFun y - c) 0 := h1
  have h3 := le_max_left (u.toFun y - c) 0
  rw [← h1', hufun] at h3
  linarith only [h3]

/-- **The weak maximum principle** (`06:224`): if the symmetric part of the field is `ν I` and
`ℓ_ξ + w` solves the equation in `□_l` with `w ∈ H¹₀(□_l)`, then `|w| ≤ ∑ᵢ |ξᵢ| 3^l`. -/
theorem frInner_abs_le_ae [NeZero d] {l : ℤ} {b : CoeffField d} {ν : ℝ} (hν : 0 < ν)
    (hb : ∀ y ζ, vecDot ζ (matVecMul (b y) ζ) = ν * vecNormSq ζ) {ξ : Vec d}
    {w : H10Function (openCubeSet (originCube d l))}
    (hw : ∀ φ : H10Function (openCubeSet (originCube d l)),
      ∫ y in openCubeSet (originCube d l),
        vecDot (matVecMul (b y) (ξ + w.toH1Function.grad y)) (φ.toH1Function.grad y) = 0) :
    ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)),
      |w.toH1Function.toFun y| ≤ (∑ j, |ξ j|) * (3 : ℝ) ^ l := by
  set M : ℝ := (∑ j, |ξ j|) * ((3 : ℝ) ^ l / 2) with hM
  have hℓ : ∀ y ∈ openCubeSet (originCube d l), |vecDot ξ y| ≤ M := fun y hy ↦ by
    rw [mem_openCubeSet_originCube_iff] at hy
    rw [hM, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith only [(hy i).1]
    · linarith only [(hy i).2]
  have hneg : ∀ y, vecDot (-ξ) y = -vecDot ξ y := fun y ↦ neg_dotProduct ξ y
  have h1 := frInner_ae_le hν hb hw (c := M) fun y hy ↦ (le_abs_self _).trans (hℓ y hy)
  have h2 := frInner_ae_le hν hb (ξ := -ξ) (w := (-1 : ℝ) • w) (fun φ ↦ by
      have h : ∀ y, vecDot (matVecMul (b y) (-ξ + ((-1 : ℝ) • w).toH1Function.grad y))
            (φ.toH1Function.grad y) =
          -vecDot (matVecMul (b y) (ξ + w.toH1Function.grad y)) (φ.toH1Function.grad y) :=
        fun y ↦ by
        have hg : -ξ + ((-1 : ℝ) • w).toH1Function.grad y = -(ξ + w.toH1Function.grad y) := by
          change -ξ + (-1 : ℝ) • w.toH1Function.grad y = _
          rw [neg_one_smul, neg_add]
        rw [hg, show matVecMul (b y) (-(ξ + w.toH1Function.grad y)) =
          -matVecMul (b y) (ξ + w.toH1Function.grad y) from Matrix.mulVec_neg _ _]
        exact neg_dotProduct _ _
      simp only [h, integral_neg, hw φ, neg_zero])
    (c := M) fun y hy ↦ by
      rw [hneg]
      exact (neg_le_abs _).trans (hℓ y hy)
  refine (h1.and (h2.and (ae_restrict_mem (isOpen_openCubeSet _).measurableSet))).mono
    fun y ⟨h1, h2, hy⟩ ↦ ?_
  rw [hneg, show ((-1 : ℝ) • w).toH1Function.toFun y = (-1 : ℝ) * w.toH1Function.toFun y from rfl,
    neg_one_mul] at h2
  have h3 := abs_le.1 (hℓ y hy)
  have hM2 : (∑ j, |ξ j|) * (3 : ℝ) ^ l = 2 * M := by rw [hM]; ring
  rw [hM2]
  exact abs_le.2 ⟨by linarith only [h2, h3.2], by linarith only [h1, h3.1]⟩

end AnomalousScaling
