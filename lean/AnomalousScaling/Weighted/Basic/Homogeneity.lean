module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.Defs.IsWeakSolution
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Homogeneity
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The homogeneity bound

AZ Lemma `l.wt.basic`(a), the homogeneity bound of Definition `d.wt.window`
(`sections/08-weighted.tex:21,91-96`): `𝒞_V(∇u) ≤ 𝒩_V(u;g)^p S*_V(a)` for every
`(u,g) ∈ 𝒜_V(a)`. When `𝒩_V(u;g) = ∞` this says `S*_V(a) > 0`, which is proved with the adjoint
problem. Only uniform ellipticity of `a` is used.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (normalizedL2On IsDivFormWeakSolutionOn)
open scoped ENNReal Pointwise Topology

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- `ℓ_ξ + w`, for a weak solution `w ∈ H¹₀(U)`, as an element of `H¹(U)`. -/
theorem exists_h1_of_isWeakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {a : CoeffField d} {ξ : Vec d} {g : VectorL2 U}
    {w : ZeroTraceSobolev U} (hw : IsWeakSolution U a ξ g w) :
    ∃ u : H1Function U,
      (∃ ψ : H10Function U, u.toFun = fun x ↦ vecDot ξ x + ψ.toH1Function.toFun x) ∧
      u.toFun =ᵐ[volume.restrict U] (fun x ↦ vecDot ξ x + ZeroTraceSobolev.toL2 w x) ∧
      u.grad =ᵐ[volume.restrict U]
        (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x) ∧
      IsDivFormWeakSolutionOn a U u g := by
  have : IsFiniteMeasure (volumeMeasureOn U) :=
    hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  obtain ⟨ψ, hψ1, hψ2⟩ := ZeroTraceSobolev.exists_h10Function hU w
  set u : H1Function U :=
    H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ + ψ.toH1Function
  have hgrad : u.grad =ᵐ[volume.restrict U]
      (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x) := by
    rw [← hψ2]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, h2]
    change (H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ).grad x +
      ψ.toH1Function.grad x = _
    rw [H1Function.affineOnIsSobolevRegularDomain_grad]
    rfl
  have hfun : u.toFun = fun x ↦ vecDot ξ x + ψ.toH1Function.toFun x := funext fun x ↦
    congrArg (· + ψ.toH1Function.toFun x)
      (H1Function.affineOnIsSobolevRegularDomain_apply hU.isSobolevRegularDomain ξ x)
  refine ⟨u, ⟨ψ, hfun⟩, ?_, hgrad, fun φ ↦ ?_⟩
  · rw [← hψ1, hfun]
    filter_upwards [ψ.toH1Function.coeFn_toScalarL2] with x hx
    rw [hx]
  have h := hw (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function] at h
  have hφ : hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2
      =ᵐ[volume.restrict U] φ.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, h2]
    rfl
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad, hφ] with x h1 h2
    rw [h1, h2]
  · filter_upwards [hφ] with x hx
    rw [hx]

/-- If `𝒩_V(u;g) = 0` then `u` is constant and `𝒞_V(∇u) = 0`. -/
private theorem windowCellMoment_eq_zero_of_normalizedSize {σbar : ℤ → ℝ} {Cδ : ℝ} {n : ℤ}
    {e' : Vec d} {p : ℝ} (hp : p ≠ 0) {V : Window d} (hn : n + 2 ≤ V.scale)
    (u : H1Function V.carrier) {g : Vec d → Vec d}
    (hN : normalizedSize σbar Cδ V.scale V.carrier u.toFun g = 0) :
    windowCellMoment n e' p V u.grad = 0 := by
  have hU := isDomain_window V
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hvol : 0 < (volume V.carrier).toReal := ENNReal.toReal_pos
    (hU.1.measure_pos volume hU.2.2).ne' hU.2.1.measure_lt_top.ne
  set m := volumeAverage V.carrier u.toFun
  have hint : Integrable (fun x ↦ (u.toFun x - m) ^ 2) (volume.restrict V.carrier) :=
    (u.memL2.sub (memLp_const m)).integrable_sq
  have h0 : ∫ x in V.carrier, (u.toFun x - m) ^ 2 = 0 := by
    have h := ENNReal.ofReal_eq_zero.1 (add_eq_zero.1 hN).1
    have h1 : normalizedL2On V.carrier (fun x ↦ u.toFun x - m) ≤ 0 :=
      nonpos_of_mul_nonpos_right h (zpow_pos three_pos _)
    have h2 := Real.sqrt_eq_zero'.1 (le_antisymm h1 (Real.sqrt_nonneg _))
    exact le_antisymm (nonpos_of_mul_nonpos_right h2 (inv_pos.2 hvol))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hu : u.toFun =ᵐ[volume.restrict V.carrier] fun _ ↦ m := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 h0] with x hx
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
  have hloc : ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict V.carrier) →
      LocallyIntegrableOn f V.carrier volume := fun f hf ↦
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable one_le_two)
  have hgrad : u.grad =ᵐ[volume.restrict V.carrier] fun _ ↦ 0 := by
    have hi : ∀ i, (fun x ↦ u.grad x i) =ᵐ[volume.restrict V.carrier] fun _ ↦ (0 : ℝ) := by
      intro i
      have hc : HasWeakPartialDerivOn V.carrier i (fun _ : Vec d ↦ m) fun _ ↦ 0 := by
        have h := HasWeakPartialDerivOn.of_contDiff (U := V.carrier) (i := i)
          (f := fun _ : Vec d ↦ m) contDiff_const
        simpa using h
      have hw : HasWeakPartialDerivOn V.carrier i (fun _ : Vec d ↦ m) fun x ↦ u.grad x i := by
        intro φ hφ hc' hsub
        rw [← u.hasWeakGradient i φ hφ hc' hsub]
        refine integral_congr_ae ?_
        filter_upwards [hu] with x hx
        rw [hx]
      exact HasWeakPartialDerivOn.ae_eq hU.1 (hloc _ (u.gradMemL2 i))
        (hloc _ (memLp_const 0)) hw hc
    filter_upwards [ae_all_iff.2 hi] with x hx
    exact funext hx
  rw [windowCellMoment_congr_ae hn e' p hgrad]
  have h := windowCellMoment_smul n e' (p := p) (c := 0) le_rfl hn fun _ : Vec d ↦ (0 : Vec d)
  simp only [smul_zero, Real.zero_rpow hp, zero_mul] at h
  exact h

/-- The homogeneity bound for pairs of finite size; no condition on `a` is needed. -/
theorem ofReal_windowCellMoment_le_of_normalizedSize_ne_top {σbar : ℤ → ℝ} {Cδ : ℝ} {n : ℤ}
    (e' : Vec d) {p : ℝ} (hp : 0 < p) {V : Window d} (hn : n + 2 ≤ V.scale) {a : CoeffField d}
    {u : H1Function V.carrier} {g : Vec d → Vec d} (hu : IsAdmissiblePair V a u g)
    (htop : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≠ ∞) :
    ENNReal.ofReal (windowCellMoment n e' p V u.grad) ≤
      normalizedSize σbar Cδ V.scale V.carrier u.toFun g ^ p *
        maximalObservable σbar Cδ n e' p V a := by
  set N := normalizedSize σbar Cδ V.scale V.carrier u.toFun g with hN
  rcases eq_or_ne N 0 with h0 | h0
  · rw [windowCellMoment_eq_zero_of_normalizedSize hp.ne' hn u (hN ▸ h0), ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨t, ht, htN⟩ : ∃ t : ℝ, 0 < t ∧ N = ENNReal.ofReal t :=
    ⟨N.toReal, ENNReal.toReal_pos h0 htop, (ENNReal.ofReal_toReal htop).symm⟩
  have h1 : normalizedSize σbar Cδ V.scale V.carrier (t⁻¹ • u).toFun
      (fun y ↦ t⁻¹ • g y) ≤ 1 := by
    change normalizedSize σbar Cδ V.scale V.carrier (fun y ↦ t⁻¹ * u.toFun y) _ ≤ 1
    rw [normalizedSize_smul σbar Cδ V.scale V.carrier (inv_pos.2 ht), ← hN, htN,
      ← ENNReal.ofReal_mul (inv_pos.2 ht).le, inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  have h2 := le_maximalObservable n e' p (hu.smul t⁻¹) h1
  change ENNReal.ofReal (windowCellMoment n e' p V fun y ↦ t⁻¹ • u.grad y) ≤ _ at h2
  rw [windowCellMoment_smul n e' (inv_pos.2 ht).le hn] at h2
  have h3 : ENNReal.ofReal (windowCellMoment n e' p V u.grad) = ENNReal.ofReal (t ^ p) *
      ENNReal.ofReal (t⁻¹ ^ p * windowCellMoment n e' p V u.grad) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← mul_assoc,
      ← Real.mul_rpow ht.le (inv_pos.2 ht).le, mul_inv_cancel₀ ht.ne', Real.one_rpow, one_mul]
  rw [h3, htN, ENNReal.ofReal_rpow_of_pos ht]
  exact mul_le_mul' le_rfl h2

private theorem holderHalfSeminorm_ne_top_of_contDiff {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (U : Set (Vec d)) (i : Fin d) :
    holderHalfSeminorm U (fun x ↦ ψ x • basisVec i) ≠ ∞ := by
  obtain ⟨K, hK⟩ := (hψ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).lipschitzWith_of_hasCompactSupport
    hc one_ne_zero
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K + 2 * M))
    (iInf₂_le_of_le _ Filter.EventuallyEq.rfl
      (iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ ENNReal.ofReal_le_ofReal ?_))
  have hnorm : vecNorm (ψ x • basisVec i - ψ y • basisVec i) = |ψ x - ψ y| := by
    have h : (basisVec i : Vec d) = Pi.single i 1 := by
      funext j
      simp only [basisVec_apply, Pi.single_apply]
    rw [← sub_smul, h, vecNorm, WithLp.toLp_smul, norm_smul, PiLp.toLp_single, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs]
  rw [hnorm]
  set r := vecNorm (x - y) with hr
  have hr0 : 0 ≤ r := vecNorm_nonneg _
  have hdist : ‖x - y‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr0).2 fun j ↦ PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) j
  refine div_le_of_le_mul₀ (Real.rpow_nonneg hr0 _) (add_nonneg K.2 (by positivity)) ?_
  have h1 : |ψ x - ψ y| ≤ K * r := by
    rw [← Real.norm_eq_abs, ← dist_eq_norm]
    exact (hK.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm]) K.2)
  have h2 : |ψ x - ψ y| ≤ 2 * M := by
    rw [← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM x) (hM y))
  rw [← Real.sqrt_eq_rpow]
  rcases le_total r 1 with h | h
  · have h3 : r ≤ √r := Real.le_sqrt_of_sq_le (by
      rw [sq]
      exact mul_le_of_le_one_left hr0 h)
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right (by positivity)) h3 hr0
      (add_nonneg K.2 (by positivity)))
  · exact h2.trans ((le_add_of_nonneg_left K.2).trans
      (le_mul_of_one_le_right (add_nonneg K.2 (by positivity)) (Real.one_le_sqrt.2 h)))

private theorem isUniformlyElliptic_transpose {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) : IsUniformlyElliptic U fun x ↦ matTranspose (a x) := by
  refine ⟨fun i j ↦ ha.1 j i, ?_⟩
  obtain ⟨lam, hlam, h⟩ := ha.2
  refine ⟨lam, hlam, h.mono fun x hx ζ ↦ (hx ζ).trans_eq ?_⟩
  rw [show matVecMul (matTranspose (a x)) ζ = Matrix.vecMul ζ (a x) from
    Matrix.mulVec_transpose _ _]
  exact (Matrix.dotProduct_mulVec _ _ _).trans (dotProduct_comm _ _)

/-- `S*_V(a) > 0`: with `v*` the solution of the adjoint problem forced by `1_{Q₀} Re'` and a
smooth forcing which pairs with `∇v*`, the solution `u` has `(∇u)_{Q₀} · Re' ≠ 0`. -/
theorem maximalObservable_pos [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} {e' : Vec d}
    (he' : e' ≠ 0) {p : ℝ} (hp : 0 < p) {V : Window d} (hn : n + 2 ≤ V.scale) {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) : 0 < maximalObservable σbar Cδ n e' p V a := by
  have hdom := isDomain_window V
  have hconv : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  have h0 : (0 : Fin d → ℤ) ∈ cellIndex d n (V.scale - 2) := by
    have h : ((3 : ℝ) ^ n • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
      funext i
      simp
    change _ ∈ openCubeSet (originCube d (V.scale - 2))
    rw [h, mem_openCubeSet_originCube_iff]
    intro i
    have : (0 : ℝ) < (3 : ℝ) ^ (V.scale - 2) := zpow_pos three_pos _
    constructor <;> simp only [Pi.zero_apply] <;> linarith only [this]
  set c : Vec d := V.centre + (3 : ℝ) ^ n • fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ) with hc
  set Q := rotCube (V.rot : Mat d) c n with hQ
  have hQdom := rotCube_isDomain V.rot.2 c n
  have hQm : MeasurableSet Q := hQdom.1.measurableSet
  have hQW : Q ⊆ V.carrier := cell_subset_carrier hn h0
  have hQvol : 0 < (volume Q).toReal := ENNReal.toReal_pos
    (hQdom.1.measure_pos volume hQdom.2.2).ne' hQdom.2.1.measure_lt_top.ne
  have hclQ : closure Q ⊆ V.carrier ∧ IsCompact (closure Q) := by
    have hcont : Continuous (matVecMul (V.rot : Mat d)) :=
      (Matrix.mulVecLin (V.rot : Mat d)).continuous_of_finiteDimensional
    have hcpt : IsCompact (closure (cube c n)) := (cube_isDomain c n).2.1.isCompact_closure
    have hsub : closure (cube c n) ⊆ cube V.centre V.scale := by
      have hbox : closure (cube c n) ⊆ {x | ∀ i, |x i - c i| ≤ (3 : ℝ) ^ n / 2} := by
        refine closure_minimal (fun x hx i ↦ ?_) ?_
        · rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hx
          have := hx i
          simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at this
          exact abs_le.2 ⟨by linarith only [this.1], by linarith only [this.2]⟩
        · rw [Set.ofPred_forall]
          exact isClosed_iInter fun i ↦
            isClosed_le (((continuous_apply i).sub continuous_const).abs) continuous_const
      intro x hx
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
      intro i
      have h1 := abs_le.1 (hbox hx i)
      have h2 : (3 : ℝ) ^ n < (3 : ℝ) ^ V.scale := zpow_lt_zpow_right₀ (by norm_num) (by lia)
      have h3 : c i = V.centre i := by simp [hc]
      simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply]
      constructor <;> linarith only [h1.1, h1.2, h2, h3]
    have hsubQ : closure Q ⊆ matVecMul (V.rot : Mat d) '' closure (cube c n) :=
      closure_minimal (Set.image_mono subset_closure) (hcpt.image hcont).isClosed
    exact ⟨hsubQ.trans (Set.image_mono hsub),
      (hcpt.image hcont).of_isClosed_subset isClosed_closure hsubQ⟩
  set η : Vec d := matVecMul (V.rot : Mat d) e' with hη
  have hηsq : 0 < vecDot η η := by
    have h : η ≠ 0 := fun h ↦ he' (by
      rw [← matVecMul_transpose_matVecMul V.rot.2 e', ← hη, h]
      exact Matrix.mulVec_zero _)
    refine lt_of_le_of_ne (vecNormSq_nonneg η) fun h' ↦ h ?_
    exact dotProduct_self_eq_zero.1 h'.symm
  -- the adjoint problem
  have hg0 : MemLp (Q.indicator fun _ ↦ η) 2 (volume.restrict V.carrier) :=
    (memLp_const η).indicator hQm
  set g0 : VectorL2 V.carrier := hg0.toLp _
  have hat := isUniformlyElliptic_transpose ha
  set z := solutionZeroTrace V.carrier hdom _ hat 0 g0
  have hz : IsWeakSolution V.carrier (fun x ↦ matTranspose (a x)) 0 g0 z :=
    (eq_solution_iff _ hdom _ hat 0 g0 z).1 rfl
  -- the flux of `1_{Q₀} η` against a test function
  have hflux : ∀ G : Vec d → Vec d, (∫ x in V.carrier, vecDot (g0 x) (G x)) =
      ∫ x in Q, vecDot η (G x) := fun G ↦ by
    have h : (fun x ↦ vecDot (g0 x) (G x)) =ᵐ[volume.restrict V.carrier]
        Q.indicator fun x ↦ vecDot η (G x) := by
      filter_upwards [hg0.coeFn_toLp] with x hx
      rw [show g0 x = _ from hx]
      by_cases h : x ∈ Q <;> simp [h, vecDot]
    rw [integral_congr_ae h, integral_indicator hQm, Measure.restrict_restrict hQm,
      Set.inter_eq_left.2 hQW]
  -- `∇v*` does not vanish
  have hpair : ∃ (i : Fin d) (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∫ x in V.carrier, ψ x *
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    set G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) with hG
    have hG0 : ∀ i, ∀ᵐ x ∂volume, x ∈ V.carrier → G x i = 0 := fun i ↦ by
      refine hdom.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun ψ hψ hψc hψs ↦ ?_
      · exact locallyIntegrableOn_of_locallyIntegrable_restrict
          ((MemLp.eval (Lp.memLp G) i).locallyIntegrable one_le_two)
      · have hz' : ∀ x ∉ V.carrier, ψ x • G x i = 0 := fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h), zero_smul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
        exact hcon i ψ hψ hψc
    obtain ⟨χ, hχ, -, hχ1, hχs⟩ :=
      exists_contDiff_one_on_compact_tsupport_subset hclQ.2 hclQ.1 hdom.1
    set L : Vec d →L[ℝ] ℝ := ∑ i, η i • ContinuousLinearMap.proj i with hL
    have hf : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ χ x * L x := hχ.mul L.contDiff
    have hfs : tsupport (fun x ↦ χ x * L x) ⊆ V.carrier :=
      (tsupport_mul_subset_left (f := χ) (g := L)).trans hχs
    have hfc : HasCompactSupport fun x ↦ χ x * L x :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hdom.2.1.subset hfs)
    set φ := H10Function.ofContDiff hdom.1 hf hfc hfs
    have hφQ : ∀ x ∈ Q, φ.toH1Function.grad x = η := fun x hx ↦ by
      have heq : (fun y ↦ χ y * L y) =ᶠ[𝓝 x] L := by
        filter_upwards [hQdom.1.mem_nhds hx] with y hy
        rw [show χ y = 1 from by simpa using hχ1 (subset_closure hy), one_mul]
      funext i
      change fderiv ℝ (fun y ↦ χ y * L y) x (basisVec i) = η i
      rw [heq.fderiv_eq, L.fderiv]
      simp [hL, basisVec_apply]
    have h := hz (ZeroTraceSobolev.ofH10Function φ)
    rw [ZeroTraceSobolev.gradient_ofH10Function] at h
    have hφ : hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2
        =ᵐ[volume.restrict V.carrier] φ.toH1Function.grad := by
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
        φ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
      rw [h1, h2]
      rfl
    have hleft : (∫ x in V.carrier, vecDot (matVecMul (matTranspose (a x)) (0 + G x))
        (hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae (s := V.carrier) (ae_all_iff.2 hG0),
        ae_restrict_mem hdom.1.measurableSet] with x hx hxW
      rw [show G x = 0 from funext fun i ↦ hx i hxW, add_zero,
        show matVecMul (matTranspose (a x)) 0 = 0 from Matrix.mulVec_zero _]
      simp [vecDot]
    have hright : (∫ x in V.carrier, vecDot (g0 x)
        (hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)) =
          (volume Q).toReal * vecDot η η := by
      rw [hflux, integral_congr_ae (g := fun _ ↦ vecDot η η), setIntegral_const, smul_eq_mul]
      · rfl
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQW hφ, ae_restrict_mem hQm]
        with x h1 h2
      rw [h1, hφQ x h2]
    rw [← hG, hleft, hright, eq_comm, neg_eq_zero] at h
    exact (mul_pos hQvol hηsq).ne' h
  obtain ⟨i, ψ, hψ, hψc, hne⟩ := hpair
  -- the solution with the smooth forcing `ψ e_i`
  set g : Vec d → Vec d := fun x ↦ ψ x • basisVec i with hg
  have hgL : MemLp g 2 (volume.restrict V.carrier) := by
    have hcont : Continuous g := hψ.continuous.smul continuous_const
    exact (hcont.memLp_of_hasCompactSupport hψc.smul_right).restrict _
  set gL : VectorL2 V.carrier := hgL.toLp _
  set w := solutionZeroTrace V.carrier hdom a ha 0 gL
  have hw : IsWeakSolution V.carrier a 0 gL w := (eq_solution_iff _ hdom a ha 0 gL w).1 rfl
  obtain ⟨u, -, -, hugrad, husol⟩ := exists_h1_of_isWeakSolution hconv hw
  have hadm : IsAdmissiblePair V a u g := by
    refine ⟨hgL, fun φ ↦ (husol φ).trans (congrArg Neg.neg (integral_congr_ae ?_))⟩
    filter_upwards [hgL.coeFn_toLp] with x hx
    rw [show gL x = g x from hx]
  have htop : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (holderHalfSeminorm_ne_top_of_contDiff hψ hψc _ i))⟩
  -- testing each equation with the other solution
  have hdual : (∫ x in Q, vecDot η
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)) =
      ∫ x in V.carrier, ψ x *
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x i := by
    have h1 := hz w
    have h2 := hw z
    have hsym : ∀ x (v₁ v₂ : Vec d), vecDot (matVecMul (matTranspose (a x)) v₁) v₂ =
        vecDot (matVecMul (a x) v₂) v₁ := fun x v₁ v₂ ↦ by
      rw [show matVecMul (matTranspose (a x)) v₁ = Matrix.vecMul v₁ (a x) from
        Matrix.mulVec_transpose _ _]
      exact (Matrix.dotProduct_mulVec _ _ _).symm.trans (dotProduct_comm _ _)
    simp only [zero_add, hsym] at h1 h2
    rw [h2, neg_inj, hflux] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hgL.coeFn_toLp] with x hx
    rw [show gL x = g x from hx, hg]
    simp [vecDot, basisVec_apply]
  have hC : 0 < windowCellMoment n e' p V u.grad := by
    have hfin := finite_cellIndex_window (d := d) (show n ≤ V.scale - 2 by lia)
    have havg : vecDot η (volumeAverageVec Q u.grad) ≠ 0 := by
      have : IsFiniteMeasure (volume.restrict Q) :=
        isFiniteMeasure_restrict.2 hQdom.2.1.measure_lt_top.ne
      have hint : ∀ j, Integrable (fun x ↦ u.grad x j) (volume.restrict Q) := fun j ↦
        ((u.gradMemL2 j).mono_measure (Measure.restrict_mono hQW le_rfl)).integrable one_le_two
      have h : vecDot η (volumeAverageVec Q u.grad) =
          (volume Q).toReal⁻¹ * ∫ x in Q, vecDot η (u.grad x) := by
        simp only [vecDot, volumeAverageVec, volumeAverage]
        rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
      rw [h]
      refine mul_ne_zero (inv_ne_zero hQvol.ne') ?_
      rw [integral_congr_ae (g := fun x ↦ vecDot η
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)), hdual]
      · exact hne
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQW hugrad] with x hx
      rw [hx, zero_add]
    rw [windowCellMoment, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine div_pos (Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ⟨0, hfin.mem_toFinset.2 h0, Real.rpow_pos_of_pos (abs_pos.2 havg) _⟩) ?_
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have h := ofReal_windowCellMoment_le_of_normalizedSize_ne_top e' hp hn hadm htop
  refine pos_iff_ne_zero.2 fun h' ↦ ?_
  rw [h', mul_zero] at h
  exact (ENNReal.ofReal_pos.2 hC).not_ge h

/-- **The homogeneity bound** (`d.wt.window`, `l.wt.basic`(a)):
`𝒞_V(∇u) ≤ 𝒩_V(u;g)^p S*_V(a)` for every `(u,g) ∈ 𝒜_V(a)`. -/
theorem ofReal_windowCellMoment_le_maximalObservable [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ}
    {e' : Vec d} (he' : e' ≠ 0) {p : ℝ} (hp : 0 < p) {V : Window d} (hn : n + 2 ≤ V.scale)
    {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) {u : H1Function V.carrier}
    {g : Vec d → Vec d} (hu : IsAdmissiblePair V a u g) :
    ENNReal.ofReal (windowCellMoment n e' p V u.grad) ≤
      normalizedSize σbar Cδ V.scale V.carrier u.toFun g ^ p *
        maximalObservable σbar Cδ n e' p V a := by
  rcases eq_or_ne (normalizedSize σbar Cδ V.scale V.carrier u.toFun g) ∞ with h | h
  · rw [h, ENNReal.top_rpow_of_pos hp,
      ENNReal.top_mul (maximalObservable_pos σbar Cδ he' hp hn ha).ne']
    exact le_top
  · exact ofReal_windowCellMoment_le_of_normalizedSize_ne_top e' hp hn hu h

end AnomalousScaling.Weighted
