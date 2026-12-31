module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Optional sampling at a bounded optional time

Let `X` be a real martingale indexed by `ℝ≥0`, almost surely right continuous and dominated on
every interval `[0, v]` by an integrable variable, and let `T ≤ K` be an *optional* time:
`{T < s} ∈ ℱ_s` for every `s`.  Then `X_T` is integrable and `E[X_T] = E[X_0]`
(`ljstop_integral_stoppedValue_eq`); for bounded `X` moreover `X_K - X_T` and `X_T` are
orthogonal (`ljstop_integral_sq_sub_stoppedValue`).  No augmentation of the filtration is used:
the strict dyadic ceilings `(⌊2ⁿT⌋ + 1)/2ⁿ`, capped at `K`, are stopping times of `ℱ` with finite
range which decrease to `T`.

Source: Step 5 of the proof of Proposition 4.4(d) (07:59).
-/

public section

namespace LagrangianIntermittency.Stochastic

open Filter MeasureTheory Topology
open scoped NNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} {K : ℝ≥0}

/-- A bounded optional time is the limit from above of stopping times with countable range that
obey the same bound: the strict dyadic ceilings, capped at the bound. -/
private lemma ljstop_exists_approx (hT : ∀ s : ℝ≥0, MeasurableSet[ℱ s] {ω | T ω < s})
    (hTK : ∀ ω, T ω ≤ K) :
    ∃ S : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime ℱ fun ω ↦ (S n ω : WithTop ℝ≥0)) ∧
      (∀ n, (Set.range fun ω ↦ (S n ω : WithTop ℝ≥0)).Countable) ∧
      (∀ n ω, S n ω ≤ K) ∧
      ∀ ω, Tendsto (fun n ↦ S n ω) atTop (𝓝[≥] (T ω)) := by
  set R : ℕ → Ω → ℝ≥0 := fun n ω ↦ ((⌊2 ^ n * T ω⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n with hR
  have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n ↦ by positivity
  have hlt : ∀ n ω, T ω < R n ω := fun n ω ↦ by
    simp only [hR, lt_div_iff₀' (h2 n), Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hle : ∀ n ω, R n ω ≤ T ω + (1 / 2) ^ n := fun n ω ↦ by
    simp only [hR, div_le_iff₀ (h2 n), add_mul, one_div, inv_pow,
      inv_mul_cancel₀ (h2 n).ne', Nat.cast_add, Nat.cast_one]
    rw [mul_comm (T ω)]
    gcongr
    exact Nat.floor_le zero_le
  refine ⟨fun n ω ↦ min (R n ω) K, fun n i ↦ ?_, fun n ↦ ?_, fun n ω ↦ min_le_right _ _,
    fun ω ↦ ?_⟩
  · have hset : {ω | R n ω ≤ i} = {ω | T ω < (⌊2 ^ n * i⌋₊ : ℝ≥0) / 2 ^ n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hR, div_le_iff₀' (h2 n), lt_div_iff₀' (h2 n)]
      rw [← Nat.le_floor_iff zero_le, Nat.add_one_le_iff, Nat.floor_lt zero_le]
    have hR' : MeasurableSet[ℱ i] {ω | R n ω ≤ i} := by
      rw [hset]
      refine ℱ.mono ?_ _ (hT _)
      rw [div_le_iff₀' (h2 n)]
      exact Nat.floor_le zero_le
    simp only [WithTop.coe_le_coe, min_le_iff, Set.ofPred_or]
    exact hR'.union (MeasurableSet.const _)
  · refine (Set.countable_range fun k : ℕ ↦
      ((min ((k : ℝ≥0) / 2 ^ n) K : ℝ≥0) : WithTop ℝ≥0)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨⌊2 ^ n * T ω⌋₊ + 1, rfl⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
      le_min (hlt n ω).le (hTK ω)⟩
    have hub : Tendsto (fun n : ℕ ↦ T ω + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (T ω)) := by
      simpa using tendsto_const_nhds.add
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun n ↦ le_min (hlt n ω).le (hTK ω)) fun n ↦ (min_le_left _ _).trans (hle n ω)

/-- The approximation of `X_T` used in all the statements below: the values of `X` at the
stopping times of `ljstop_exists_approx` are conditional expectations of `X_K` and converge
almost surely to `X_T`. -/
private lemma ljstop_exists_condExp [IsFiniteMeasure μ] (hX : Martingale X ℱ μ)
    (hright : ∀ᵐ ω ∂μ, ∀ v, ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici v) v)
    (hT : ∀ s : ℝ≥0, MeasurableSet[ℱ s] {ω | T ω < s}) (hTK : ∀ ω, T ω ≤ K) :
    ∃ (S : ℕ → Ω → ℝ≥0) (G : ℕ → MeasurableSpace Ω), (∀ n, G n ≤ m) ∧ (∀ n ω, S n ω ≤ K) ∧
      (∀ n, (fun ω ↦ X (S n ω) ω) =ᵐ[μ] μ[X K | G n]) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (S n ω) ω) atTop (𝓝 (X (T ω) ω)) := by
  obtain ⟨S, hS, hrange, hSK, hlim⟩ := ljstop_exists_approx hT hTK
  have hSK' : ∀ n ω, (S n ω : WithTop ℝ≥0) ≤ K := fun n ω ↦ WithTop.coe_le_coe.2 (hSK n ω)
  refine ⟨S, fun n ↦ (hS n).measurableSpace, fun n ↦ (hS n).measurableSpace_le, hSK,
    fun n ↦ ?_, ?_⟩
  · exact hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hS n) (hSK' n)
      (hrange n)
  · filter_upwards [hright] with ω hω
    exact (hω (T ω)).tendsto.comp (hlim ω)

/-- The value at a bounded optional time of an almost surely right continuous martingale which is
dominated on bounded time intervals by integrable variables is integrable. -/
theorem ljstop_integrable_stoppedValue [IsFiniteMeasure μ] (hX : Martingale X ℱ μ)
    (hright : ∀ᵐ ω ∂μ, ∀ v, ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici v) v)
    {G : ℝ≥0 → Ω → ℝ} (hG : ∀ v, Integrable (G v) μ)
    (hdom : ∀ v, ∀ᵐ ω ∂μ, ∀ t ≤ v, |X t ω| ≤ G v ω)
    (hT : ∀ s : ℝ≥0, MeasurableSet[ℱ s] {ω | T ω < s}) (hTK : ∀ ω, T ω ≤ K) :
    Integrable (fun ω ↦ X (T ω) ω) μ := by
  obtain ⟨S, H, hH, -, hcond, hlim⟩ := ljstop_exists_condExp hX hright hT hTK
  refine (hG K).mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
    ((stronglyMeasurable_condExp.mono (hH n)).aestronglyMeasurable).congr (hcond n).symm) hlim) ?_
  filter_upwards [hdom K] with ω hω
  exact hω _ (hTK ω)

/-- **Optional sampling at a bounded optional time** for an almost surely right continuous
martingale which is dominated on bounded time intervals by integrable variables. -/
theorem ljstop_integral_stoppedValue_eq [IsFiniteMeasure μ] (hX : Martingale X ℱ μ)
    (hright : ∀ᵐ ω ∂μ, ∀ v, ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici v) v)
    {G : ℝ≥0 → Ω → ℝ} (hG : ∀ v, Integrable (G v) μ)
    (hdom : ∀ v, ∀ᵐ ω ∂μ, ∀ t ≤ v, |X t ω| ≤ G v ω)
    (hT : ∀ s : ℝ≥0, MeasurableSet[ℱ s] {ω | T ω < s}) (hTK : ∀ ω, T ω ≤ K) :
    ∫ ω, X (T ω) ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  obtain ⟨S, H, hH, hSK, hcond, hlim⟩ := ljstop_exists_condExp hX hright hT hTK
  have hn : ∀ n, ∫ ω, X (S n ω) ω ∂μ = ∫ ω, X 0 ω ∂μ := fun n ↦ by
    rw [integral_congr_ae (hcond n), integral_condExp (hH n),
      ← integral_congr_ae (hX.condExp_ae_eq (zero_le (a := K))), integral_condExp (ℱ.le 0)]
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (G K)
    (fun n ↦ ((stronglyMeasurable_condExp.mono (hH n)).aestronglyMeasurable).congr
      (hcond n).symm) (hG K)
    (fun n ↦ (hdom K).mono fun ω hω ↦ hω _ (hSK n ω)) hlim
  simp only [hn] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- For a bounded almost surely right continuous martingale and an optional time `T ≤ K`, the
increment `X_K - X_T` is orthogonal to `X_T`:
`E[(X_K - X_T)²] = E[X_K²] - E[X_T²]`. -/
theorem ljstop_integral_sq_sub_stoppedValue [IsFiniteMeasure μ] (hX : Martingale X ℱ μ)
    (hright : ∀ᵐ ω ∂μ, ∀ v, ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici v) v)
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ C)
    (hT : ∀ s : ℝ≥0, MeasurableSet[ℱ s] {ω | T ω < s}) (hTK : ∀ ω, T ω ≤ K) :
    ∫ ω, (X K ω - X (T ω) ω) ^ 2 ∂μ =
      (∫ ω, X K ω ^ 2 ∂μ) - ∫ ω, X (T ω) ω ^ 2 ∂μ := by
  obtain ⟨S, H, hH, -, hcond, hlim⟩ := ljstop_exists_condExp hX hright hT hTK
  set Y : ℕ → Ω → ℝ := fun n ↦ μ[X K | H n]
  have hXK : AEStronglyMeasurable (X K) μ := (hX.integrable K).aestronglyMeasurable
  have hY : ∀ n, AEStronglyMeasurable (Y n) μ := fun n ↦
    (stronglyMeasurable_condExp.mono (hH n)).aestronglyMeasurable
  have hYC : ∀ n, ∀ᵐ ω ∂μ, ‖Y n ω‖ ≤ C := fun n ↦ by
    filter_upwards [hcond n, hC] with ω h1 h2
    exact (congrArg norm h1).symm.trans_le (h2 _)
  have hYlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (X (T ω) ω)) := by
    filter_upwards [hlim, ae_all_iff.2 hcond] with ω h1 h2
    exact h1.congr h2
  have hXT : AEStronglyMeasurable (fun ω ↦ X (T ω) ω) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hY hYlim
  have hXTC : ∀ᵐ ω ∂μ, ‖X (T ω) ω‖ ≤ C := hC.mono fun ω h ↦ h _
  have hXKC : ∀ᵐ ω ∂μ, ‖X K ω‖ ≤ C := hC.mono fun ω h ↦ h _
  -- the orthogonality at the approximating stopping times
  have hn : ∀ n, ∫ ω, Y n ω * X K ω ∂μ = ∫ ω, Y n ω * Y n ω ∂μ := fun n ↦ by
    have hpull : μ[Y n * X K | H n] =ᵐ[μ] Y n * Y n :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        ((hX.integrable K).bdd_mul (hY n) (hYC n)) (hX.integrable K)
    calc ∫ ω, Y n ω * X K ω ∂μ = ∫ ω, (μ[Y n * X K | H n]) ω ∂μ := (integral_condExp (hH n)).symm
      _ = ∫ ω, Y n ω * Y n ω ∂μ := integral_congr_ae hpull
  have hcross : ∫ ω, X (T ω) ω * X K ω ∂μ = ∫ ω, X (T ω) ω * X (T ω) ω ∂μ := by
    have h1 : Tendsto (fun n ↦ ∫ ω, Y n ω * X K ω ∂μ) atTop
        (𝓝 (∫ ω, X (T ω) ω * X K ω ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * C)
        (fun n ↦ (hY n).mul hXK) (integrable_const _) (fun n ↦ ?_)
        (hYlim.mono fun ω h ↦ h.mul_const _)
      filter_upwards [hYC n, hXKC] with ω a b
      rw [norm_mul]
      exact mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)
    have h2 : Tendsto (fun n ↦ ∫ ω, Y n ω * Y n ω ∂μ) atTop
        (𝓝 (∫ ω, X (T ω) ω * X (T ω) ω ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * C)
        (fun n ↦ (hY n).mul (hY n)) (integrable_const _) (fun n ↦ ?_)
        (hYlim.mono fun ω h ↦ h.mul h)
      filter_upwards [hYC n] with ω a
      rw [norm_mul]
      exact mul_le_mul a a (norm_nonneg _) ((norm_nonneg _).trans a)
    simp only [hn] at h1
    exact tendsto_nhds_unique h1 h2
  have iKK : Integrable (fun ω ↦ X K ω * X K ω) μ := (hX.integrable K).bdd_mul hXK hXKC
  have iTK : Integrable (fun ω ↦ X (T ω) ω * X K ω) μ := (hX.integrable K).bdd_mul hXT hXTC
  have iTT : Integrable (fun ω ↦ X (T ω) ω * X (T ω) ω) μ :=
    (Integrable.of_bound hXT C hXTC).bdd_mul hXT hXTC
  have hexp : (fun ω ↦ (X K ω - X (T ω) ω) * (X K ω - X (T ω) ω)) = fun ω ↦
      X K ω * X K ω - 2 * (X (T ω) ω * X K ω) + X (T ω) ω * X (T ω) ω := by
    funext ω
    ring
  simp only [sq]
  rw [hexp, integral_add (f := fun ω ↦ X K ω * X K ω - 2 * (X (T ω) ω * X K ω)) _ iTT,
    integral_sub iKK (iTK.const_mul 2), integral_const_mul, hcross]
  · ring
  · exact iKK.sub (iTK.const_mul 2)

end LagrangianIntermittency.Stochastic
