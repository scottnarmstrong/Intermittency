module

public import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SpontaneousStochasticity.Viscous.Stopped.DirichletApproximation
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Piecewise

/-! # The stopped Dirichlet identity with smooth boundary values -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Set Filter
open scoped ENNReal NNReal BoundedContinuousFunction ZeroAtInfty Topology

noncomputable section

variable {d : ℕ} {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d}

private theorem stopped_uniform_limit {Q : Set (Vec d)} (hQ : IsOpen Q)
    (u : Vec d → ℝ) (φ : Vec d → ℝ) (v : ℕ → C(Vec d, ℝ))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hvφ : ∀ n y, y ∉ Q → |v n y - φ y| ≤ ε n)
    (hvu : ∀ n, ∀ᵐ y ∂volume.restrict Q, |u y - v n y| ≤ ε n) :
    ∃ V : C(Vec d, ℝ), (∀ y ∉ Q, V y = φ y) ∧
      (u =ᵐ[volume.restrict Q] fun y => V y) ∧
      TendstoUniformly (fun n y => v n y) V atTop := by
  have hdiff (m n : ℕ) (y : Vec d) : dist (v m y) (v n y) ≤ ε m + ε n := by
    by_cases hy : y ∈ Q
    · let g (w : Vec d) := dist (v m w) (v n w)
      have hg : Continuous g := (v m).continuous.dist (v n).continuous
      have hbound : (fun w => min (g w) (ε m + ε n)) =ᵐ[volume.restrict Q] g := by
        filter_upwards [hvu m, hvu n] with w hwm hwn
        refine min_eq_left ((dist_triangle (v m w) (u w) (v n w)).trans ?_)
        rw [Real.dist_eq, abs_sub_comm (v m w), Real.dist_eq]
        exact add_le_add hwm hwn
      have he := Measure.eqOn_open_of_ae_eq hbound hQ
        (hg.min continuous_const).continuousOn hg.continuousOn hy
      exact min_eq_left_iff.mp he
    · refine (dist_triangle (v m y) (φ y) (v n y)).trans ?_
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ y)]
      exact add_le_add (hvφ m y hy) (hvφ n y hy)
  have hc : UniformCauchySeqOn (fun n y => v n y) atTop (univ : Set (Vec d)) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun δ hδ => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hε.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨N, fun m hm n hn y _ => (hdiff m n y).trans_lt ?_⟩
    exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves δ)
  choose V hV using fun y : Vec d => cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ y))
  have huni := tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto (fun y _ => hV y))
  have hcont := huni.continuous (Eventually.of_forall fun n => (v n).continuous).frequently
  refine ⟨⟨V, hcont⟩, ?_, ?_, huni⟩
  · intro y hy
    have h := le_of_tendsto_of_tendsto' (((hV y).sub_const (φ y)).abs) hε
      (fun n => hvφ n y hy)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  · filter_upwards [ae_all_iff.mpr hvu] with y hy
    have h := le_of_tendsto_of_tendsto' (((hV y).const_sub (u y)).abs) hε hy
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private theorem stopped_integral_tendsto_uniform {Q : Set (Vec d)} (hQ : IsOpen Q)
    (hc : IsCompact (closure Q)) {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (t : NNReal) (x : Vec d) (hx : x ∈ Q)
    (v : ℕ → C(Vec d, ℝ)) (V : C(Vec d, ℝ))
    (h : TendstoUniformly (fun n y => v n y) V atTop) :
    Tendsto (fun n => ∫ w, v n (w (ContinuousPath.exitTimeTrunc Q t w)) ∂(L x).toMeasure)
      atTop (𝓝 (∫ w, V (w (ContinuousPath.exitTimeTrunc Q t w)) ∂(L x).toMeasure)) := by
  let T (w : ContinuousPath (Vec d)) := w (ContinuousPath.exitTimeTrunc Q t w)
  let m := (L x).toMeasure
  have hint (f : C(Vec d, ℝ)) : Integrable (fun w => f (T w)) m :=
    integrable_viscous_stopped_eval hM hQ hc t hx f.continuous
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 2) (half_pos hε)] with n hn
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := m) (f := fun w => v n (T w) - V (T w)) (C := ε / 2)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hn (T w)).le)
  rw [probReal_univ, mul_one, integral_sub (hint (v n)) (hint V)] at hnorm
  exact hnorm.trans_lt (half_lt_self hε)

/-- Lemma 7.4(i) for smooth boundary data. The representative agrees with
the given smooth function on the entire complement of the cube. -/
theorem viscous_stopped_dirichlet (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : openCube z r →ᵇ ℝ) (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (u : H1Function (openCube z r))
    (hu0 : MemH10 (openCube z r) (fun y => u.toFun y - ψ y))
    (hu : letI : NeZero d := ⟨by omega⟩
      IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a
        (openCube z r) (extendCubeDatum (openCube z r) f) u) :
    ∃ v : C(Vec d, ℝ),
      (∀ y ∉ openCube z r, v y = ψ y) ∧
      (u.toFun =ᵐ[volume.restrict (openCube z r)] fun y => v y) ∧
      ∀ (t : NNReal) (x : Vec d), x ∈ openCube z r →
        (∫ w, v (w (ContinuousPath.exitTimeTrunc (openCube z r) t w))
          ∂(L x).toMeasure) =
          v x - ∫ w, cubeStoppedIntegral (openCube z r) t f w ∂(L x).toMeasure := by
  classical
  let : NeZero d := ⟨by omega⟩
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  have hc : IsCompact (closure Q) := hQ.isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : Vec d)
  obtain ⟨χ, hχ, _, hχone, hχsupp⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset hc hR Metric.isOpen_ball
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Vec d) R).of_isClosed_subset
      (isClosed_tsupport χ) (hχsupp.trans Metric.ball_subset_closedBall)
  let φ : C₀(Vec d, ℝ) :=
    { toFun := χ * ψ
      continuous_toFun := hχ.continuous.mul hψ.continuous
      zero_at_infty' := hχc.mul_right.is_zero_at_infty }
  have hφψ : EqOn φ ψ (closure Q) := by
    intro y hy
    change χ y * ψ y = ψ y
    have hyχ : χ y = 1 := hχone hy
    rw [hyχ, one_mul]
  let p := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    ((hχ.mul hψ).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
  have hp : p.toFun = φ := rfl
  have hup : MemH10 Q (fun y => u.toFun y - p.toFun y) := by
    obtain ⟨w, hw⟩ := hu0
    have h := memH10_of_ae_eq_h10 hQ (u - p) w (by
      filter_upwards [ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with y hy
      simp only [H1Function.sub_toFun, hp, hw]
      rw [hφψ (subset_closure hy)])
    simpa only [H1Function.sub_toFun] using h
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hvφ hvu hvstop using fun n =>
    exists_viscous_stopped_dirichlet_approximation hd hL z hr f u p φ hp hup hu
      (ε := ε n) (by dsimp only [ε]; positivity)
  obtain ⟨V, hVφ, hVu, huni⟩ := stopped_uniform_limit hQ.isOpen u.toFun φ v ε hε hvφ hvu
  let W : C(Vec d, ℝ) := ⟨Q.piecewise V ψ, continuous_piecewise
    (fun y hy => by
      rw [hQ.isOpen.frontier_eq] at hy
      exact (hVφ y hy.2).trans (hφψ hy.1)) V.continuous.continuousOn hψ.continuous.continuousOn⟩
  have hWV : EqOn W V (closure Q) := by
    intro y hy
    change Q.piecewise V ψ y = V y
    by_cases hyQ : y ∈ Q
    · exact piecewise_eq_of_mem Q V ψ hyQ
    · rw [piecewise_eq_of_notMem Q V ψ hyQ, hVφ y hyQ]
      exact (hφψ hy).symm
  refine ⟨W, fun y hy => piecewise_eq_of_notMem Q V ψ hy, ?_, fun t x hx => ?_⟩
  · filter_upwards [hVu, ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with y hy hyQ
    exact hy.trans (hWV (subset_closure hyQ)).symm
  · obtain ⟨_, hM⟩ := hL.1
    have hEq : (fun w => W (w (ContinuousPath.exitTimeTrunc Q t w))) =ᵐ[(L x).toMeasure]
        fun w => V (w (ContinuousPath.exitTimeTrunc Q t w)) :=
      (ae_viscous_stopped_mem_closure hM hQ.isOpen t hx).mono fun _ hw => hWV hw
    rw [integral_congr_ae hEq, hWV (subset_closure hx)]
    have hi := stopped_integral_tendsto_uniform hQ.isOpen hc hM t x hx v V huni
    have hvlim := (huni.tendsto_at x).sub_const
      (∫ w, cubeStoppedIntegral Q t f w ∂(L x).toMeasure)
    exact tendsto_nhds_unique hi (hvlim.congr fun n => (hvstop n t x hx).symm)

end

end SpontaneousStochasticity.Viscous
