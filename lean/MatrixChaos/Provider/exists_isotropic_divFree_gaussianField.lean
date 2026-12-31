module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Fields.Smooth.Energy
import MatrixChaos.Fields.Smooth.FieldLaw
import MatrixChaos.Fields.Smooth.SmoothVersion
import MatrixChaos.Fields.Smooth.GaussianVersion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Proof of `MatrixChaos.exists_isotropic_divFree_gaussianField`: non-vacuity of Lemma 2.3 and Assumption 3.1: a
smooth isotropic divergence-free Gaussian field with compactly supported covariance exists. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped InnerProductSpace Topology ENNReal NNReal

namespace MatrixChaos.Provider

open Fields.Smooth

variable {d : ℕ}

private theorem isonormal_weighted_sum {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω}
    {W : H → Ω → ℝ} (U : H →ₗᵢ[ℝ] Lp ℝ 2 P) (hU : ∀ h, ⇑(U h) =ᵐ[P] W h)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (g : ι → H) :
    W (∑ i, c i • g i) =ᵐ[P] fun ω => ∑ i, c i * W (g i) ω := by
  refine (hU _).symm.trans ?_
  rw [map_sum]
  simp only [map_smul]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hi (i : ι) : ⇑(c i • U (g i)) =ᵐ[P] fun ω => c i * W (g i) ω :=
    (Lp.coeFn_smul _ _).trans ((hU _).mono fun _ h => congrArg (c i * ·) h)
  filter_upwards [ae_all_iff.2 hi] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hω i

private theorem field_basis_sum (v : FieldSpace d) :
    (∑ i : Fin d, v i • EuclideanSpace.single i 1) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

private theorem jacobian_mulVec_component {f : FieldSpace d → Fin d → ℝ}
    (hf : Differentiable ℝ f) (x : FieldSpace d) (v : Fin d → ℝ) (i : Fin d) :
    (jacobian f x *ᵥ v) i =
      fderiv ℝ (fun z => f z i) x ((WithLp.toLp 2 v) : FieldSpace d) := by
  let V : FieldSpace d := WithLp.toLp 2 v
  have he (j : Fin d) :
      fderiv ℝ f x (EuclideanSpace.single j 1) i =
        fderiv ℝ (fun z => f z i) x (EuclideanSpace.single j 1) := by
    exact (congrArg (fun L : FieldSpace d →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (fderiv_apply (hf x) i)).symm
  change (∑ j, fderiv ℝ f x (EuclideanSpace.single j 1) i * v j) =
    fderiv ℝ (fun z => f z i) x V
  simp_rw [he, mul_comm _ (v _)]
  conv_rhs => rw [← field_basis_sum V, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

private theorem exists_divFree_modification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin d → FieldSpace d → Ω → ℝ}
    (hm : ∀ i, Measurable (Function.uncurry fun ω x => Y i x ω))
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => Y i x ω)
    (hdiv : ∀ x, ∀ᵐ ω ∂P, ∑ i : Fin d,
      fderiv ℝ (fun y => Y i y ω) x (EuclideanSpace.single i 1) = 0) :
    ∃ ψ : Ω → FieldSpace d → Fin d → ℝ,
      (∀ x, Measurable (fun ω => ψ ω x)) ∧ (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω)) ∧
      (∀ ω x, (jacobian (ψ ω) x).trace = 0) ∧
      ∀ᵐ ω ∂P, ∀ x i, ψ ω x i = Y i x ω := by
  classical
  let divY (ω : Ω) (x : FieldSpace d) :=
    ∑ i : Fin d, fderiv ℝ (fun y => Y i y ω) x (EuclideanSpace.single i 1)
  have hc (ω : Ω) : Continuous (divY ω) :=
    continuous_finsetSum _ fun i _ =>
      ((hs i ω).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨s, hsC, hsd⟩ := TopologicalSpace.exists_countable_dense (FieldSpace d)
  let : Countable s := hsC.to_subtype
  have hae : ∀ᵐ ω ∂P, ∀ x : s, divY ω x = 0 := ae_all_iff.mpr fun x => hdiv x
  let bad := toMeasurable P {ω | ¬ ∀ x : s, divY ω x = 0}
  have hb : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hb0 : P bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hae)
  have hbad : ∀ᵐ ω ∂P, ω ∉ bad := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hb0
  let ψ (ω : Ω) (x : FieldSpace d) (i : Fin d) := if ω ∈ bad then 0 else Y i x ω
  have hψs (ω : Ω) : ContDiff ℝ (⊤ : ℕ∞) (ψ ω) := by
    apply contDiff_pi.mpr
    intro i
    by_cases hw : ω ∈ bad
    · simpa only [ψ, ite_eq_left hw] using (contDiff_const :
        ContDiff ℝ (⊤ : ℕ∞) (fun _ : FieldSpace d => (0 : ℝ)))
    · simpa only [ψ, ite_eq_right hw] using hs i ω
  refine ⟨ψ, fun x => Measurable.of_eval fun i => ?_, hψs, fun ω x => ?_, ?_⟩
  · exact Measurable.ite hb measurable_const ((hm i).comp (measurable_id.prodMk measurable_const))
  · by_cases hw : ω ∈ bad
    · have hzero : ψ ω = fun _ => 0 := by funext y i; simp only [ψ, ite_eq_left hw, Pi.zero_apply]
      change (∑ i, fderiv ℝ (ψ ω) x (EuclideanSpace.single i 1) i) = 0
      have hder : fderiv ℝ (fun _ : FieldSpace d => (0 : Fin d → ℝ)) x = 0 :=
        (hasFDerivAt_const (0 : Fin d → ℝ) x).fderiv
      rw [hzero, hder]
      simp only [_root_.zero_apply, Pi.zero_apply, Finset.sum_const_zero]
    · have hgood : ∀ y : s, divY ω y = 0 := not_not.mp fun h =>
        hw (subset_toMeasurable _ _ h)
      have hd : divY ω x = 0 := (Set.EqOn.closure (fun y hy => hgood ⟨y, hy⟩)
        (hc ω) continuous_const) (hsd x)
      change (∑ i, fderiv ℝ (ψ ω) x (EuclideanSpace.single i 1) i) = 0
      have heq (i : Fin d) : (fun y => ψ ω y i) = fun y => Y i y ω := by
        simp only [ψ, ite_eq_right hw]
      have hcoord (i : Fin d) : fderiv ℝ (ψ ω) x (EuclideanSpace.single i 1) i =
          fderiv ℝ (fun y => ψ ω y i) x (EuclideanSpace.single i 1) := by
        exact (congrArg (fun L : FieldSpace d →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
          (fderiv_apply ((hψs ω).differentiable (by simp) x) i)).symm
      simp_rw [hcoord, heq]
      exact hd
  · filter_upwards [hbad] with ω hω x i using ite_eq_right hω

private theorem scaled_kernel_deriv (a : ℝ) (u x v : FieldSpace d) :
    fderiv ℝ (fun y => a • fieldKernel u y) x v = a • fderiv ℝ (fieldKernel u) x v := by
  rw [fderiv_fun_const_smul ((fieldKernel_smooth u).differentiable (by simp) x),
    _root_.smul_apply]

private theorem rotated_basis_coordinate (R : Matrix (Fin d) (Fin d) ℝ) (hR) (i j : Fin d) :
    (orthogonalFieldIso R hR).symm (EuclideanSpace.single i 1) j = R i j := by
  rw [orthogonalFieldIso_symm_apply]
  change (Rᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = R i j
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- Non-vacuity of Lemma 2.3 and of Assumption 3.1 (not a statement of the paper): a field satisfying all hypotheses
of Lemma 2.3 exists, with smooth sample paths, a covariance `Q_ik(z) = E[ψ_i(z) ψ_k(0)]` which vanishes for
`|z| ≥ R₀`, and `θ = 1`. -/
theorem exists_isotropic_divFree_gaussianField (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess (fun x ω => ψ ω x) P ∧
      (∀ x, ∫ ω, ψ ω x ∂P = 0) ∧ IsStationaryField P ψ ∧ IsIsotropicField P ψ ∧
      (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω)) ∧ (∀ ω x, (jacobian (ψ ω) x).trace = 0) ∧
      (∃ R₀ : ℝ, ∀ z : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖z‖ →
        ∀ i k, ∫ ω, ψ ω z i * ψ ω 0 k ∂P = 0) ∧
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
        ∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P = 1 := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨Ω, mΩ, P, W, hP, _, hW, hmean, hcov, hlin⟩ := exists_isonormal (FieldNoise d)
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  let U := isonormalToL2 hW hcov hlin
  have hU := isonormalToL2_ae_eval hW hcov hlin
  obtain ⟨c, hc, henergy⟩ := exists_fieldKernel_directional_energy hd
  let a := (Real.sqrt c)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let u (i : Fin d) : FieldSpace d := EuclideanSpace.single i 1
  let g (i : Fin d) (x : FieldSpace d) := a • fieldKernel (u i) x
  have hg (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (g i) :=
    (fieldKernel_smooth (u i)).const_smul a
  choose Y hYm hYs hYa hYd using fun i : Fin d =>
    exists_smooth_isonormal_version hW hmean hcov hlin (hg i)
  have hdiv (x : FieldSpace d) : ∀ᵐ ω ∂P, ∑ i : Fin d,
      fderiv ℝ (fun y => Y i y ω) x (u i) = 0 := by
    let D (i : Fin d) := fderiv ℝ (g i) x (u i)
    have hsum : ∑ i, D i = 0 := by
      simp only [D, g, scaled_kernel_deriv, ← Finset.smul_sum, u, fieldKernel_divergence, smul_zero]
    have hW0 : W 0 =ᵐ[P] (0 : Ω → ℝ) := by
      have he := (hU (0 : FieldNoise d)).symm
      rw [map_zero] at he
      exact he.trans (Lp.coeFn_zero ℝ 2 P)
    have he := (isonormal_weighted_sum U hU (fun _ : Fin d => 1) D).symm
    simp only [one_smul, one_mul, hsum] at he
    filter_upwards [ae_all_iff.2 (fun i => hYd i x (u i)), he.trans hW0] with ω hω hz
    refine (Finset.sum_congr rfl fun i _ => hω i).trans hz
  obtain ⟨ψ, hψm, hψs, hψdiv, hψY⟩ := exists_divFree_modification hYm hYs hdiv
  have hψ (x : FieldSpace d) (i : Fin d) : (fun ω => ψ ω x i) =ᵐ[P] W (g i x) := by
    refine Filter.EventuallyEq.trans ?_ (hYa i x)
    exact hψY.mono fun _ hw => hw x i
  have hψD (x v : FieldSpace d) (i : Fin d) :
      (fun ω => fderiv ℝ (fun y => ψ ω y i) x v) =ᵐ[P] W (fderiv ℝ (g i) x v) := by
    refine Filter.EventuallyEq.trans (hψY.mono ?_) (hYd i x v)
    intro ω hω
    exact congrArg (fun h => fderiv ℝ h x v) (funext fun y => hω y i)
  have hGauss : IsGaussianProcess (fun x ω => ψ ω x) P :=
    (isGaussianProcess_isonormal_coordinates hW (fun x i => g i x)).congr fun x =>
      (ae_all_iff.2 (hψ x)).mono fun _ hw => (funext hw).symm
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨Ω, mΩ, P, ψ, hP, hGauss, ?_, ?_, ?_, hψs, hψdiv, ?_, ?_⟩
  · intro x
    ext i
    let L : (Fin d → ℝ) →L[ℝ] ℝ := .proj i
    change L (∫ ω, ψ ω x ∂P) = 0
    rw [← L.integral_comp_comm (hGauss.hasGaussianLaw_eval x).integrable]
    exact (integral_congr_ae (hψ x i)).trans (hmean _)
  · intro h
    exact identDistrib_isonormal_coordinates hW hmean hcov i₀
      (fun x => hψm (x + h)) hψm (fun x => hψ (x + h)) hψ
      (fun x y i j => by
        simp only [g, real_inner_smul_left, real_inner_smul_right, fieldKernel_stationary])
  · intro R hR
    let S := orthogonalFieldIso R hR
    let r (x : FieldSpace d) (ω : Ω) := R *ᵥ ψ ω (S.symm x)
    let k (x : FieldSpace d) (i : Fin d) := a • fieldKernel (S.symm (u i)) (S.symm x)
    have hrm (x : FieldSpace d) : Measurable (r x) := Measurable.of_eval fun i => by
      change Measurable (fun ω => ∑ j : Fin d, R i j * ψ ω (S.symm x) j)
      exact Finset.measurable_sum _ fun j _ =>
        (measurable_const (a := R i j)).mul ((measurable_pi_apply j).comp (hψm (S.symm x)))
    have hr (x : FieldSpace d) (i : Fin d) : (fun ω => r x ω i) =ᵐ[P] W (k x i) := by
      have hcoord (j : Fin d) : (S.symm (u i)) j = R i j :=
        rotated_basis_coordinate R hR i j
      have hsum : ∑ j : Fin d, R i j • g j (S.symm x) = k x i := by
        calc
          _ = a • (∑ j : Fin d, R i j • fieldKernel (u j) (S.symm x)) := by
            simp only [g, Finset.smul_sum, smul_comm (R i _) a]
          _ = _ := by
            rw [← fieldKernel_finset_sum]
            change a • fieldKernel (∑ j, R i j • EuclideanSpace.single j 1) (S.symm x) = _
            simp_rw [← hcoord]
            rw [field_basis_sum]
      have he := (isonormal_weighted_sum U hU (R i) (fun j => g j (S.symm x))).symm
      rw [hsum] at he
      refine Filter.EventuallyEq.trans ?_ he
      filter_upwards [ae_all_iff.2 (hψ (S.symm x))] with ω hω
      simp only [r, Matrix.mulVec, dotProduct, hω]
    have hrot := identDistrib_isonormal_coordinates hW hmean hcov i₀ hrm hψm hr hψ
      (fun x y i j => by
        simp only [g, k, real_inner_smul_left, real_inner_smul_right]
        rw [← fieldKernel_rotate S, S.apply_symm_apply, S.apply_symm_apply,
          S.apply_symm_apply, S.apply_symm_apply])
    simpa only [r, S, orthogonalFieldIso_symm_apply] using hrot
  · refine ⟨5, fun z hz i j => ?_⟩
    refine (integral_congr_ae ((hψ z i).mul (hψ 0 j))).trans ((hcov _ _).trans ?_)
    simp only [g, real_inner_smul_left, real_inner_smul_right,
      fieldKernel_short_range _ _ _ hz, mul_zero]
  · intro e he
    let v : FieldSpace d := WithLp.toLp 2 e
    have hv : ‖v‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← he]
      exact Finset.sum_congr rfl fun i _ => pow_two _
    let X (i : Fin d) (ω : Ω) := fderiv ℝ (fun y => ψ ω y i) 0 v
    let K (i : Fin d) := fderiv ℝ (g i) 0 v
    have hX (i : Fin d) : X i =ᵐ[P] W (K i) := hψD 0 v i
    have hXi (i : Fin d) : Integrable (fun ω => X i ω * X i ω) P := by
      have hm := (((hW.hasGaussianLaw_eval (K i)).memLp_two).ae_eq (hX i).symm)
      exact hm.integrable_mul hm
    calc
      _ = ∫ ω, ∑ i : Fin d, X i ω * X i ω ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [dotProduct, jacobian_mulVec_component ((hψs ω).differentiable (by simp)), X, v]
      _ = ∑ i : Fin d, ∫ ω, X i ω * X i ω ∂P := integral_finsetSum _ (fun i _ => hXi i)
      _ = ∑ i : Fin d, ‖K i‖ ^ 2 := Finset.sum_congr rfl fun i _ =>
        (integral_congr_ae ((hX i).mul (hX i))).trans
          ((hcov _ _).trans (real_inner_self_eq_norm_sq _))
      _ = a ^ 2 * c := by
        simp only [K, g, scaled_kernel_deriv, norm_smul, Real.norm_of_nonneg ha,
          mul_pow, ← Finset.mul_sum, u, henergy v hv]
      _ = 1 := by
        rw [show a ^ 2 = c⁻¹ by simp only [a, inv_pow, Real.sq_sqrt hc.le]]
        exact inv_mul_cancel₀ hc.ne'

end MatrixChaos.Provider
