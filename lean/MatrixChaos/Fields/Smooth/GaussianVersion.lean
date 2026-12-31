module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Common.Kolmogorov.Modification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-! # Continuous versions of isonormal evaluations

A smooth Hilbert-valued profile has locally Lipschitz increments. The Gaussian moment
identity transfers these bounds to the real-valued evaluations used in the field construction.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Fields.Smooth

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- The isonormal evaluations form a linear isometry after passing to equivalence classes. -/
noncomputable def isonormalToL2 (hW : IsGaussianProcess W P)
    (hcov : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ)
    (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun ω => a * W h ω + W k ω) :
    H →ₗᵢ[ℝ] Lp ℝ 2 P := by
  let U (h : H) := ((hW.hasGaussianLaw_eval h).memLp_two).toLp (W h)
  have hU (h : H) : ⇑(U h) =ᵐ[P] W h := MemLp.coeFn_toLp _
  have hzero : (W (0 : H)) =ᵐ[P] 0 := by
    filter_upwards [hlin 1 0 0] with ω hω
    simp only [smul_zero, add_zero, one_mul] at hω
    exact (add_eq_left.mp hω.symm)
  refine
    { toFun := U
      map_add' := fun h k => Lp.ext ?_
      map_smul' := fun a h => Lp.ext ?_
      norm_map' := fun h => ?_ }
  · refine (hU _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [hlin 1 h k, hU h, hU k] with ω ha hh hk
    change W (h + k) ω = U h ω + U k ω
    simpa only [one_smul, one_mul, hh, hk] using ha
  · refine (hU _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [hlin a h 0, hU h, hzero] with ω ha hh hz
    change W (a • h) ω = a * U h ω
    rw [show W 0 ω = 0 from hz, add_zero, add_zero] at ha
    rw [hh]
    exact ha
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, ← hcov h h]
    apply integral_congr_ae
    filter_upwards [hU h] with ω hω
    change ⟪U h ω, U h ω⟫_ℝ = W h ω * W h ω
    rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, pow_two]

theorem isonormalToL2_ae_eval (hW : IsGaussianProcess W P)
    (hcov : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ)
    (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun ω => a * W h ω + W k ω) (h : H) :
    ⇑(isonormalToL2 hW hcov hlin h) =ᵐ[P] W h := by
  unfold isonormalToL2
  exact MemLp.coeFn_toLp (hW.hasGaussianLaw_eval h).memLp_two

private theorem isonormal_moment (hW : IsGaussianProcess W P)
    (hmean : ∀ h, ∫ ω, W h ω ∂P = 0)
    (hcov : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ h, ∫⁻ ω, ‖W h ω‖ₑ ^ p ∂P = C * ‖h‖ₑ ^ p := by
  let C := ∫⁻ r : ℝ, ‖r‖ₑ ^ p ∂gaussianReal 0 1
  have hmem : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top
  have hC : C ≠ ∞ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hmem
    simpa only [ENNReal.toReal_ofReal hp.le, id_eq] using this.ne
  refine ⟨C.toNNReal, fun h => ?_⟩
  have hlaw := (hW.hasGaussianLaw_eval h).map_eq_gaussianReal
  have hvar : Var[W h; P] = ‖h‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (hW.aemeasurable h) (hmean h)]
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using hcov h h
  have hlaw' : P.map (W h) = (gaussianReal 0 1).map (fun r => ‖h‖ * r) := by
    rw [hlaw, hmean h, hvar, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.coe_toNNReal _ (sq_nonneg _)
  rw [← lintegral_map' (f := fun r : ℝ => ‖r‖ₑ ^ p) (by fun_prop) (hW.aemeasurable h), hlaw',
    lintegral_map (by fun_prop) (by fun_prop), ENNReal.coe_toNNReal hC]
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, enorm_norm]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]

/-- Smooth profiles evaluated against isonormal noise have continuous versions. -/
theorem exists_continuous_isonormal_version {d : ℕ}
    (hW : IsGaussianProcess W P) (hmean : ∀ h, ∫ ω, W h ω ∂P = 0)
    (hcov : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ)
    (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun ω => a * W h ω + W k ω)
    {f : EuclideanSpace ℝ (Fin d) → H} (hf : ContDiff ℝ 1 f) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      Measurable (Function.uncurry fun ω x => Y x ω) ∧
      (∀ ω, Continuous fun x => Y x ω) ∧ ∀ x, Y x =ᵐ[P] W (f x) := by
  let U := isonormalToL2 hW hcov hlin
  have hU := isonormalToL2_ae_eval hW hcov hlin
  let p : ℝ := d + 1
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨C, hC⟩ := isonormal_moment hW hmean hcov hp
  have hdim : (d : ℝ) < p := lt_add_one _
  have hm : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖U (f x) ω - U (f y) ω‖ₑ ^ p ∂P ≤ M * edist x y ^ p := by
    intro R
    have hball : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) :=
      isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hball.exists_bound_of_continuousOn
      (hf.continuous_fderiv one_ne_zero).continuousOn
    let L : ℝ≥0 := Real.toNNReal M
    have hlip : LipschitzOnWith L f (closedBall 0 (R : ℝ)) :=
      Convex.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ => hf.differentiable (by norm_num) x)
        (fun x hx => by exact_mod_cast (hM x hx).trans (Real.le_coe_toNNReal M))
        (convex_closedBall _ _)
    refine ⟨C * L ^ p, fun x hx y hy => ?_⟩
    have hdiff : (fun ω => U (f x) ω - U (f y) ω) =ᵐ[P] W (f x - f y) := by
      refine (Lp.coeFn_sub _ _).symm.trans ?_
      rw [← map_sub U]
      exact hU _
    calc
      _ = ∫⁻ ω, ‖W (f x - f y) ω‖ₑ ^ p ∂P := lintegral_congr_ae <|
        hdiff.mono fun ω hω => congrArg (fun r : ℝ => ‖r‖ₑ ^ p) hω
      _ ≤ _ := ?_
    rw [hC, ENNReal.coe_mul, mul_assoc]
    have hdist := hlip (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
    rw [edist_eq_enorm_sub] at hdist
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hdist hp.le) _

  obtain ⟨Y, hYm, hYc, hYa⟩ := Kolmogorov.exists_continuous_modification_euclidean
    (P := P) (X := fun x ω => U (f x) ω) (fun x => (Lp.stronglyMeasurable _).measurable)
    hp hdim hm
  exact ⟨Y, hYm, hYc, fun x => (hYa x).trans (hU (f x))⟩

end MatrixChaos.Fields.Smooth
