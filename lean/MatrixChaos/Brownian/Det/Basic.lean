module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.tensorH
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.MomentsQ.Determinant
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Determinants of Brownian Euler limits

At a fixed time, an almost surely convergent subsequence of the products has the same
determinant limit as the exponential of the discrete log determinants. For continuous
versions, the identities at rational times give the simultaneous identity. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Brownian

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ}

/-- The fixed-time determinant of a left-ordered dyadic Brownian Euler limit. -/
theorem ae_det_dyadicLimit (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (t : ℝ≥0) {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun n : ℕ => eulerProduct G β t (2 ^ n)) atTop L) :
    ∀ᵐ ω ∂P, det (L ω) = Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2) := by
  have htrace : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, trace (β • G s ω) = 0 := fun s =>
    ae_of_all _ fun ω => by rw [trace_smul, hG.traceless, smul_zero]
  have hlog := (hG.isEulerDriver β t).ae_log_det_eulerProd (fun s _ => htrace s)
  have hc : (-(1 / 2 : ℝ) *
      ∫ _ in (0 : ℝ)..(t : ℝ), ∑ k, ∑ l, β ^ 2 * isoTensor d σS2 σΩ2 k l l k) =
      -(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2 := by
    simp only [← Finset.mul_sum, Tensor.sum_isoTensor_ijjl hd, ite_eq_left, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  obtain ⟨φ, hφ, hsub⟩ := hL.exists_seq_ae_tendsto
  filter_upwards [hlog, hsub] with ω hw hω
  have hdet := (continuous_id.matrix_det.tendsto (L ω)).comp hω
  have hexp := ((Real.continuous_exp.tendsto _).comp hw.2.1).comp hφ.tendsto_atTop
  rw [hc] at hexp
  refine tendsto_nhds_unique hdet (hexp.congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually hw.1] with n hn
  rw [Function.comp_apply, Function.comp_apply, Real.exp_log hn]
  simp only [Function.comp_apply, id_eq, eulerProduct_eq_eulerProd]

/-- Fixed-time determinant identities extend simultaneously to every time for a continuous
version whenever the deterministic determinant profile is continuous. -/
theorem ae_forall_det_of_continuousVersion
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {H : ℝ≥0 → Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y H)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) (hdet : ∀ t, ∀ᵐ ω ∂P, det (H t ω) = f t) :
    ∀ᵐ ω ∂P, ∀ t, det (Y t ω) = f t := by
  let r : ℚ → ℝ≥0 := fun q => (q : ℝ).toNNReal
  have hr : DenseRange r :=
    (show Function.Surjective Real.toNNReal from fun t => ⟨t, Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have he : ∀ᵐ ω ∂P, ∀ q : ℚ, det (Y (r q) ω) = f (r q) := by
    refine ae_all_iff.mpr fun q => ?_
    filter_upwards [hY.2.2 (r q), hdet (r q)] with ω hω hq
    exact (congrArg det hω).trans hq
  filter_upwards [he] with ω hω
  exact fun t => hr.induction_on t (isClosed_eq (hY.2.1 ω).matrix_det hf) hω

end MatrixChaos.Brownian
