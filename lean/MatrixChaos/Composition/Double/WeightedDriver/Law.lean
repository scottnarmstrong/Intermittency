module

public import MatrixChaos.Composition.Double.WeightedDriver.Integral
public import MatrixChaos.Composition.Double.Limit.Kernel
import MatrixChaos.Composition.Double.WeightedDriver.L2
import MatrixChaos.Composition.Double.Limit.Gaussian
import MatrixChaos.Composition.NvJacobian.Moment
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Common.Euler.Moments.Limit
import MatrixChaos.Tensor.Gradient.GaussianLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The joint Gaussian law of weighted noise Jacobians

The drivers in `sections/07-pf-composition.tex:75` are constructed in the original clock.
The weighted dyadic sums converge pathwise by integration by parts and in `L²` by their
finite-sum covariance identity.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem wGridSum_gaussian {I : Type*} {U : I → ℝ≥0 → Ω → ℝ}
    (hU : IsGaussianProcess (fun p : ℝ≥0 × I => U p.2 p.1) P)
    (w : ℝ → ℝ) (n : ℕ) :
    IsGaussianProcess (fun (p : (ℝ≥0 × I) × Bool) ω =>
      if p.2 then wGridSum w (U p.1.2) p.1.1 n ω else U p.1.2 p.1.1 ω) P := by
  classical
  refine hU.of_isGaussianProcess ?_
  rintro ⟨⟨r, p⟩, b⟩
  cases b
  · exact ⟨{(r, p)}, ContinuousLinearMap.proj ⟨(r, p), by simp⟩, fun _ => rfl⟩
  · let T := (Finset.range (2 ^ n + 1)).image fun j => (wGrid r n j, p)
    let e (j : ℕ) (hj : j ≤ 2 ^ n) : T :=
      ⟨(wGrid r n j, p), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩
    let E (j : T) : (T → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let L : (T → ℝ) →L[ℝ] ℝ := ∑ j : Fin (2 ^ n),
      w (wGrid r n j) • (E (e ((j : ℕ) + 1) j.isLt) - E (e j j.isLt.le))
    refine ⟨T, L, fun ω => ?_⟩
    simp only [wGridSum, L, E, _root_.sum_apply, _root_.smul_apply,
      _root_.sub_apply, ite_true, ContinuousLinearMap.proj_apply, smul_eq_mul, e, Finset.restrict_def]
    exact (Fin.sum_univ_eq_sum_range
      (fun j => w (wGrid r n j) * (U p (wGrid r n (j + 1)) ω - U p (wGrid r n j) ω)) _).symm

/-- The weighted drivers in the original clock, jointly Gaussian with continuous versions of the noise Jacobians. -/
theorem IsCompNoise.exists_wDriver (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ J B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ,
      (∀ r i, (fun ω => J r ω i) =ᵐ[P] nvJac W (y i) r) ∧
      (∀ r, Measurable (J r)) ∧ (∀ r, Measurable (B r)) ∧
      (∀ ω, Continuous fun r => J r ω) ∧ (∀ ω, Continuous fun r => B r ω) ∧
      (∀ ω r i, B r ω i = wIntegral w (fun s => J s ω i) r) ∧
      (∀ᵐ ω ∂P, B 0 ω = 0) ∧
      IsGaussianProcess (E := Fin m → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
        (fun r ω i => (Matrix.of.symm (B r ω i), Matrix.of.symm (J r ω i))) P ∧
      (∀ r i k l, ∫ ω, B r ω i k l ∂P = 0) ∧
      (∀ r r' i j k l k' l', ∫ ω, B r ω i k l * B r' ω j k' l' ∂P =
        ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), w s ^ 2 * nvKer Q k l k' l' (Real.exp s • (y i - y j))) ∧
      (∀ r r' i j k l k' l', ∫ ω, B r ω i k l * J r' ω j k' l' ∂P =
        ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), w s * nvKer Q k l k' l' (Real.exp s • (y i - y j))) := by
  have := hW.gaussian.isProbabilityMeasure
  have hXm (i : Fin m) (t : ℝ≥0) : Measurable (nvJacE W (y i) t) :=
    hW.measurable_nvJac (y i) t
  choose G hGm hGc hGa using fun i => Kolmogorov.exists_continuous_modification_nnreal
    (X := nvJacE W (y i)) (hXm i) (p := 4) (q := 2)
    (by norm_num) (by norm_num) (fun T => hW.nvJac_moment hQ (y i) T)
  let J (r : ℝ≥0) (ω : Ω) (i : Fin m) : Matrix (Fin d) (Fin d) ℝ := G i r ω
  let B (r : ℝ≥0) (ω : Ω) (i : Fin m) := wIntegral w (fun t => J t ω i) r
  let I := Fin m × Fin d × Fin d
  let U (p : I) r ω := J r ω p.1 p.2.1 p.2.2
  let V (p : I) r ω := B r ω p.1 p.2.1 p.2.2
  let K (p q : I) (s : ℝ) :=
    nvKer Q p.2.1 p.2.2 q.2.1 q.2.2 (Real.exp s • (y p.1 - y q.1))
  have hK (p q : I) : Continuous (K p q) :=
    (hQ.continuous_nvKer _ _ _ _).comp (Real.continuous_exp.smul continuous_const)
  have he (r : ℝ≥0) (p : I) : U p r =ᵐ[P] fun ω => nvJac W (y p.1) r ω p.2.1 p.2.2 := by
    filter_upwards [hGa p.1 r] with ω h
    exact congrFun (congrFun h _) _
  have hU (p : I) (r : ℝ≥0) : MemLp (U p r) 2 P :=
    (hW.memLp_nvJac _ _ _ _).ae_eq (he r p).symm
  have hUm (p : I) (r : ℝ≥0) : ∫ ω, U p r ω ∂P = 0 :=
    (integral_congr_ae (he r p)).trans ((hW.gaussian_nvJac_entries _).2 (r, p.2))
  have hcov (p q : I) (r r' : ℝ≥0) :
      (∫ ω, U p r ω * U q r' ω ∂P) = ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), K p q s := by
    exact (integral_congr_ae ((he r p).mul (he r' q))).trans
      (hW.integral_nvJac_mul_cross hQ _ _ _ _ _ _ _ _)
  have hzero (p : I) : U p 0 =ᵐ[P] 0 := by
    have hz : (∫ ω, U p 0 ω ^ 2 ∂P) = 0 := by
      simpa only [pow_two, min_self, NNReal.coe_zero, intervalIntegral.integral_same] using hcov p p 0 0
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hU p 0).integrable_sq).mp hz]
      with ω h
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  have hpath (p : I) (r : ℝ≥0) (ω : Ω) :
      Tendsto (fun n => wGridSum w (U p) r n ω) atTop (𝓝 (V p r ω)) := by
    have h := tendsto_pi_nhds.mp
      (tendsto_sum_smul_sub_wIntegral hw (J := fun t => J t ω p.1) (hGc p.1 ω) r) p.2.1
    simpa only [wGridSum, wGrid, U, V, B, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul] using tendsto_pi_nhds.mp h p.2.2
  have hL (p : I) (r : ℝ≥0) := tendsto_L2_wGridSum hw.continuous (hK p p) (hU p) (hcov p p) r (hpath p r)
  have hbase : IsGaussianProcess (fun p : ℝ≥0 × I => U p.2 p.1) P :=
    (hW.gaussian_nvJac_joint y).congr fun p => (he p.1 p.2).symm
  have hgauss : IsGaussianProcess (fun (p : (ℝ≥0 × I) × Bool) ω =>
      if p.2 then V p.1.2 p.1.1 ω else U p.1.2 p.1.1 ω) P := by
    refine isGaussianProcess_of_tendstoInL2 (l := (atTop : Filter ℕ)) (wGridSum_gaussian hbase w) ?_ ?_
    · rintro ⟨⟨r, p⟩, b⟩
      cases b
      · exact hU p r
      · exact (hL p r).1
    · rintro ⟨⟨r, p⟩, b⟩
      cases b
      · simp only [Bool.false_eq_true, ite_false, sub_self, eLpNorm_zero]
        exact tendsto_const_nhds
      · exact (hL p r).2
  refine ⟨J, B, fun r i => hGa i r, fun r => Measurable.of_eval fun i => hGm i r,
    fun r => Measurable.of_eval fun i => Measurable.of_eval fun k => Measurable.of_eval fun l => ?_,
    fun ω => continuous_pi fun i => hGc i ω, fun ω => ?_, fun _ _ _ => rfl, .of_forall fun ω => ?_,
    ?_, ?_, ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable (fun n => Finset.measurable_sum _ fun j _ => ?_)
      (tendsto_pi_nhds.mpr (hpath (i, k, l) r))
    exact (((measurable_pi_apply l).comp ((measurable_pi_apply k).comp (hGm i _))).fun_sub
      ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp (hGm i _)))).const_mul _
  · refine continuous_pi fun i => continuous_pi fun k => continuous_pi fun l => ?_
    have h : Continuous (fun r => J r ω i k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp (hGc i ω))
    have h' := (hw.continuous_deriv le_rfl).mul (h.comp continuous_real_toNNReal)
    exact (((hw.continuous.comp continuous_subtype_val).mul h).sub continuous_const).sub
      ((intervalIntegral.continuous_primitive (fun a b => h'.intervalIntegrable a b) 0).comp
        continuous_subtype_val)
  · ext i k l
    simp [B, wIntegral]
  · classical
    refine hgauss.of_isGaussianProcess fun r => ?_
    let T := Finset.univ.image fun (q : I × Bool) => ((r, q.1), q.2)
    let e (p : I) (b : Bool) : T := ⟨((r, p), b), Finset.mem_image.mpr ⟨(p, b), Finset.mem_univ _, rfl⟩⟩
    let L : (T → ℝ) →ₗ[ℝ] Fin m → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) :=
      { toFun := fun f i => (fun k l => f (e (i, k, l) true), fun k l => f (e (i, k, l) false))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨T, LinearMap.toContinuousLinearMap L, fun _ => rfl⟩
  · intro r i k l
    let S n ω : Matrix (Fin d) (Fin d) ℝ := of fun k l => wGridSum w (U (i, k, l)) r n ω
    have hS : TendstoInL2 P S atTop (fun ω => B r ω i) :=
      ⟨fun k l => (hL (i, k, l) r).1, fun k l => (hL (i, k, l) r).2⟩
    have hm := hS.tendsto_setIntegral_apply (.of_forall fun n k l =>
      memLp_wGridSum (hU (i, k, l)) w r n) MeasurableSet.univ k l
    refine tendsto_nhds_unique (by simpa only [Measure.restrict_univ] using hm) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    simp only [S, of_apply, wGridSum]
    let F (j : ℕ) (ω : Ω) := w (wGrid r n j) *
      (U (i, k, l) (wGrid r n (j + 1)) ω - U (i, k, l) (wGrid r n j) ω)
    have hF (j : ℕ) : Integrable (F j) P :=
      (((hU (i, k, l) _).sub (hU (i, k, l) _)).const_mul _).integrable (by norm_num)
    change 0 = ∫ ω, ∑ j ∈ Finset.range (2 ^ n), F j ω ∂P
    rw [integral_finsetSum _ (fun j _ => hF j)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsub {a b : ℝ≥0} : (∫ ω, U (i, k, l) a ω - U (i, k, l) b ω ∂P) = 0 := by
      exact (integral_sub ((hU _ a).integrable (by norm_num)) ((hU _ b).integrable (by norm_num))).trans
        (by rw [hUm, hUm, sub_zero])
    simp only [F, integral_const_mul, hsub, mul_zero]
  · intro r r' i j k l k' l'
    let p : I := (i, k, l)
    let q : I := (j, k', l')
    have hs (p : I) (r : ℝ≥0) n := memLp_wGridSum (hU p) w r n
    have ht (p : I) (r : ℝ≥0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hs p r) _ (hL p r).1).2 (hL p r).2
    exact (tendsto_nhds_unique
      (Tensor.tendsto_integral_mul_of_tendsto_toLp (hs p r) (hs q r') (hL p r).1 (hL q r').1 (ht p r) (ht q r'))
      (tendsto_integral_wGridSum_mul hw.continuous hw.continuous (hK p q) (hU p) (hU q) (hcov p q) r r'
        tendsto_id tendsto_id)).trans (by simp only [pow_two, K, p, q])
  · intro r r' i j k l k' l'
    let p : I := (i, k, l)
    let q : I := (j, k', l')
    have hs n := memLp_wGridSum (hU p) w r n
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hs _ (hL p r).1).2 (hL p r).2
    have hm := Tensor.tendsto_integral_mul_of_tendsto_toLp hs (fun _ => hU q r') (hL p r).1
      (hU q r') ht tendsto_const_nhds
    have h' := tendsto_integral_wGridSum_mul (v := fun _ => 1) hw.continuous continuous_const (hK p q)
      (hU p) (hU q) (hcov p q) r r' tendsto_id tendsto_id
    have heq n : wGridSum (fun _ => 1) (U q) r' n =ᵐ[P] U q r' := by
      filter_upwards [hzero q] with ω h
      rw [wGridSum_one, h, Pi.zero_apply, sub_zero]
    exact (tendsto_nhds_unique hm (h'.congr fun n => integral_congr_ae
      (EventuallyEq.rfl.mul (heq n)))).trans (by simp only [mul_one, K, p, q])

end MatrixChaos
