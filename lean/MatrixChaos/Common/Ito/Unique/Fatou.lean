module

public import MatrixChaos.Common.Euler.L2.Energy
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.Kunita.Sum.Cauchy
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # `L²` Fatou for a difference of two sequences converging in measure

If `S n → Y` and `S' n → Y'` in measure, and on a measurable set `M` the differences `S n - S' n`
agree with `L²` functions `T n` of second moments at most `b`, then `1_M (Y - Y')` is in `L²` with
second moment at most `b` (`kunita_integral_indicator_sub_le`, any normed group).  The matrix form:
if random matrices `X k` converge almost surely on a set `A` to `Y`, then for each `ε > 0` some `k`
has `energy (1_A Y) ≤ energy (X k) + ε`.
-/

public section

open MeasureTheory Filter Topology

namespace MatrixChaos

section General

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]

theorem kunita_integral_indicator_sub_le {S S' : ℕ → Ω → E} {Y Y' : Ω → E}
    (h : TendstoInMeasure P S atTop Y) (h' : TendstoInMeasure P S' atTop Y') {T : ℕ → Ω → E}
    (hT : ∀ n, MemLp (T n) 2 P) {M : Set Ω} (hM : MeasurableSet M)
    (hST : ∀ n, ∀ ω ∈ M, S n ω - S' n ω = T n ω) {b : ℝ}
    (hb : ∀ n, ∫ ω, ‖T n ω‖ ^ 2 ∂P ≤ b)
    (hY : AEStronglyMeasurable (M.indicator fun ω => Y ω - Y' ω) P) :
    MemLp (M.indicator fun ω => Y ω - Y' ω) 2 P ∧
      ∫ ω, ‖M.indicator (fun ω => Y ω - Y' ω) ω‖ ^ 2 ∂P ≤ b := by
  obtain ⟨n₁, hn₁, hae⟩ := h.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, hae'⟩ := (h'.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  have hb0 : 0 ≤ b := (integral_nonneg fun _ => by positivity).trans (hb 0)
  set m : ℕ → ℕ := fun i => n₁ (n₂ i) with hm
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => (M.indicator (T (m i))) ω) atTop
      (𝓝 (M.indicator (fun ω => Y ω - Y' ω) ω)) := by
    filter_upwards [hae, hae'] with ω h₁ h₂
    by_cases hω : ω ∈ M
    · simp only [Set.indicator_of_mem hω]
      refine ((h₁.comp hn₂.tendsto_atTop).sub h₂).congr fun i => ?_
      exact hST _ ω hω
    · simp [Set.indicator_of_notMem hω]
  have hnorm : ∀ n, eLpNorm (T n) 2 P ≤ ENNReal.ofReal (Real.sqrt b) := fun n =>
    (integral_norm_sq_le_iff (hT n) (Real.sqrt_nonneg _)).1 (by rw [Real.sq_sqrt hb0]; exact hb n)
  have hle : eLpNorm (M.indicator fun ω => Y ω - Y' ω) 2 P ≤ ENNReal.ofReal (Real.sqrt b) :=
    Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall fun i =>
      (eLpNorm_indicator_le _ hM).trans (hnorm _))
      (fun i => (hT _).aestronglyMeasurable.indicator hM) hY hlim
  have hmem : MemLp (M.indicator fun ω => Y ω - Y' ω) 2 P :=
    hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have := (integral_norm_sq_le_iff hmem (Real.sqrt_nonneg _)).2 hle
  rwa [Real.sq_sqrt hb0] at this

end General

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Fatou's lemma for energies: the energy of `1_A Y` is below `liminf` of the energies of `X k`. -/
theorem itoUnique_energy_indicator_le [IsProbabilityMeasure P] {A : Set Ω} {X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y : Ω → Matrix (Fin d) (Fin d) ℝ} {K : ℝ}
    (hX₂ : ∀ k i j, MemLp (fun ω => X k ω i j) 2 P)
    (hY : Measurable Y) (hA : MeasurableSet A) (_hYK : ∀ ω ∈ A, frobNorm (Y ω) ≤ K)
    (hlim : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun k => X k ω) atTop (𝓝 (Y ω))) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, EulerL2.energy P (A.indicator Y) ≤ EulerL2.energy P (X k) + ε := by
  open scoped Matrix.Norms.Frobenius in
  have heq (M : Matrix (Fin d) (Fin d) ℝ) : ‖M‖ = frobNorm M := by
    simp only [frobNorm, frob_eq_sum_entries, Real.sqrt_eq_rpow, Matrix.frobenius_norm_def,
      Real.norm_eq_abs, Real.rpow_two, sq_abs, ← pow_two]
  have hmeas (k : ℕ) : AEStronglyMeasurable (X k) P :=
    (aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      (hX₂ k i j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  by_contra hcon
  push Not at hcon
  have hF := kunita_integral_indicator_sub_le (P := P) (S := fun k => A.indicator (X k))
    (S' := fun _ _ => (0 : Matrix (Fin d) (Fin d) ℝ)) (Y := A.indicator Y) (Y' := fun _ => 0)
    (tendstoInMeasure_of_tendsto_ae (fun k => (hmeas k).indicator hA) ?_) 
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ =>
      tendsto_const_nhds)) (T := X) ?_ hA ?_ (b := EulerL2.energy P (A.indicator Y) - ε) ?_ ?_
  · obtain ⟨-, h2⟩ := hF
    have e (ω : Ω) : A.indicator (fun ω => A.indicator Y ω - 0) ω = A.indicator Y ω := by
      by_cases hω : ω ∈ A <;> simp [hω]
    simp only [e, heq] at h2
    unfold EulerL2.energy at h2
    linarith
  · filter_upwards [hlim] with ω hω
    by_cases hmem : ω ∈ A
    · rw [Set.indicator_of_mem hmem]
      exact (hω hmem).congr fun n => (Set.indicator_of_mem hmem (X n)).symm
    · simp only [Set.indicator_of_notMem hmem]
      exact tendsto_const_nhds
  · exact fun k => (memLp_two_iff_integrable_sq_norm (hmeas k)).2
      (by simpa only [heq] using EulerL2.integrable_sq_frobNorm (hX₂ k))
  · exact fun n ω hω => by simp [Set.indicator_of_mem hω]
  · intro n
    simp only [heq]
    exact (by linarith [hcon n] : EulerL2.energy P (X n) ≤ EulerL2.energy P (A.indicator Y) - ε)
  · have e : (A.indicator fun ω => A.indicator Y ω - 0) = A.indicator Y := by
      ext ω : 1
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [e]
    exact (show AEMeasurable (A.indicator Y : Ω → Fin d → Fin d → ℝ) P from
      (hY.indicator hA).aemeasurable).aestronglyMeasurable
end MatrixChaos
