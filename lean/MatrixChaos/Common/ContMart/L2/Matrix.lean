module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.Matrix
public import MatrixChaos.Frozen.Defs.TendstoInL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Instances.NNReal.Lemmas
import MatrixChaos.Common.ContMart.L2.Convergence

/-! # `L²` martingale convergence for matrix-valued processes

Entrywise forms of the convergence theorems for martingales on `ℝ≥0`, phrased with
`TendstoInL2`. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos.ContMart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {d : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {L : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- A matrix martingale (no path regularity) with uniformly bounded entrywise second moments
converges in `L²`, converges a.s. along the integer times, and is closed by its limit. -/
theorem tendstoInL2_of_martingale_bdd (hM : ∀ i j, Martingale (fun t ω => M t ω i j) 𝓕 P)
    (hm : ∀ t i j, MemLp (fun ω => M t ω i j) 2 P)
    (hb : ∃ C, ∀ t i j, ∫ ω, M t ω i j ^ 2 ∂P ≤ C) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ, TendstoInL2 P M atTop L ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M n ω) atTop (𝓝 (L ω))) ∧
      ∀ t i j, P[fun ω => L ω i j | 𝓕 t] =ᵐ[P] fun ω => M t ω i j := by
  obtain ⟨C, hC⟩ := hb
  have h (i j : Fin d) := exists_tendsto_eLpNorm_of_martingale_L2_bdd (hM i j)
    ⟨C, fun t => hC t i j⟩ fun t => hm t i j
  choose L hL hae hlim hce using h
  refine ⟨fun ω => Matrix.of fun i j => L i j ω, ⟨hL, hlim⟩, ?_, fun t i j => hce i j t⟩
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hae i)] with ω hω
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hω i)

/-- If a matrix martingale converges in `L²` to `L`, then it is the conditional expectation of `L`,
and its entrywise second moments are bounded by those of `L`. -/
theorem bdd_of_tendstoInL2 (hM : ∀ i j, Martingale (fun t ω => M t ω i j) 𝓕 P)
    (hL : TendstoInL2 P M atTop L) (t : ℝ≥0) (i j : Fin d) :
    (P[fun ω => L ω i j | 𝓕 t] =ᵐ[P] fun ω => M t ω i j) ∧
      MemLp (fun ω => M t ω i j) 2 P ∧ ∫ ω, M t ω i j ^ 2 ∂P ≤ ∫ ω, L ω i j ^ 2 ∂P := by
  have hce := condExp_ae_eq_of_martingale_tendsto_eLpNorm (hM i j) (hL.1 i j) (hL.2 i j) t
  have hm : MemLp (fun ω => M t ω i j) 2 P := ((hL.1 i j).condExp one_le_two).ae_eq hce
  refine ⟨hce, hm, ?_⟩
  have hsq {f : Ω → ℝ} (hf : MemLp f 2 P) :
      ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ => sq_nonneg _)]
    simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hle : eLpNorm (fun ω => M t ω i j) 2 P ≤ eLpNorm (fun ω => L ω i j) 2 P :=
    (eLpNorm_congr_ae hce).symm.trans_le (eLpNorm_condExp_le_eLpNorm _ one_le_two)
  have h := pow_le_pow_left₀ zero_le hle 2
  have h2 {f : Ω → ℝ} (hf : MemLp f 2 P) : eLpNorm f 2 P ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
    simpa only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero hf.aestronglyMeasurable
  rw [h2 hm, h2 (hL.1 i j), hsq hm, hsq (hL.1 i j)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 h

/-- An a.s. continuous matrix martingale which converges in `L²` to `L` also converges to `L`
a.s. -/
theorem ae_tendsto_of_martingale_tendstoInL2 (hM : ∀ i j, Martingale (fun t ω => M t ω i j) 𝓕 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) (hL : TendstoInL2 P M atTop L) :
    ∀ᵐ ω ∂P, Tendsto (fun t => M t ω) atTop (𝓝 (L ω)) := by
  have h (i j : Fin d) : ∀ᵐ ω ∂P, Tendsto (fun t => M t ω i j) atTop (𝓝 (L ω i j)) := by
    have hm (t : ℝ≥0) := (bdd_of_tendstoInL2 hM hL t i j).2.1
    obtain ⟨L', hL', hae, hlim, -⟩ := exists_tendsto_of_martingale_L2_bdd (hM i j)
      (hc.mono fun ω hω => hω.matrix_elem i j)
      ⟨_, fun t => (bdd_of_tendstoInL2 hM hL t i j).2.2⟩ hm
    have heq : L' =ᵐ[P] fun ω => L ω i j := by
      have hsum := hlim.add (hL.2 i j)
      rw [add_zero] at hsum
      have h0 : eLpNorm (L' - fun ω => L ω i j) 2 P = 0 := by
        refine le_antisymm (ge_of_tendsto' hsum fun t => ?_) zero_le
        have h := eLpNorm_add_le (μ := P) (f := L' - fun ω => M t ω i j)
          (g := (fun ω => M t ω i j) - fun ω => L ω i j) (p := 2) one_le_two
        rw [sub_add_sub_cancel, eLpNorm_sub_comm L' (fun ω => M t ω i j)] at h
        exact h
      rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
      exact h0.mono fun ω hω => sub_eq_zero.1 hω
    filter_upwards [hae, heq] with ω h1 h2
    rwa [← h2]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with ω hω
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hω i)

end MatrixChaos.ContMart
