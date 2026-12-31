module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Convergence in probability from convergence along tight sequences

`sections/14-forced.tex:47-55` (proof of Lemma 13.1(b)), the part without the equation.

* `tendstoInMeasure_of_tight`: `Y_ν(ω) → I(ω)` along every sequence `ν_n > 0`, `ν_n → 0`, on which
  `R_ν(ω)` is bounded, and `(R_ν)` is tight; then `Y_ν → I` in probability as `ν ↓ 0`. The limit `I`
  is not assumed to be measurable.
* `exists_seq_ae_tendsto_of_countable`: one sequence of parameters for countably many limits in
  probability (the choice of `ν_j` and the Borel–Cantelli lemma).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- If `Y_n(ω) → I(ω)` along the `n` with `R_n(ω) ≤ A`, then the (outer) measure of
`{R_n ≤ A, |Y_n - I| ≥ e}` tends to zero. Here `I` need not be measurable: these sets are inside
sets defined by `Y_n - Y_m`, `m ≥ n`. -/
private theorem tendsto_measure_of_bounded {Y : ℕ → Ω → ℝ} {R : ℕ → Ω → ℝ≥0∞} {I : Ω → ℝ} {A : ℝ≥0∞}
    (hY : ∀ n, AEMeasurable (Y n) μ) (hR : ∀ n, AEMeasurable (R n) μ)
    (h : ∀ᵐ ω ∂μ, ∀ e > 0, ∃ N, ∀ n ≥ N, R n ω ≤ A → dist (Y n ω) (I ω) < e) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n ↦ μ {ω | R n ω ≤ A ∧ e ≤ dist (Y n ω) (I ω)}) atTop (𝓝 0) := by
  let B (n : ℕ) : Set Ω := {ω | R n ω ≤ A}
  let F (n : ℕ) : Set Ω := B n ∩ ((⋃ k, ⋂ m, ⋂ _ : k ≤ m, (B m)ᶜ) ∪
    ⋃ m, ⋃ _ : n ≤ m, B m ∩ {ω | e / 2 ≤ dist (Y n ω) (Y m ω)})
  have hB (n) : NullMeasurableSet (B n) μ := nullMeasurableSet_le (hR n) aemeasurable_const
  have hF (n) : NullMeasurableSet (F n) μ :=
    (hB n).inter ((NullMeasurableSet.iUnion fun k ↦ .iInter fun m ↦ .iInter fun _ ↦
      (hB m).compl).union
      (.iUnion fun m ↦ .iUnion fun _ ↦
        (hB m).inter (nullMeasurableSet_le aemeasurable_const ((hY n).dist (hY m)))))
  have hF0 : Tendsto (fun n ↦ μ (F n)) atTop (𝓝 0) := by
    have hmk : ∀ᵐ ω ∂μ, ∀ n, ω ∈ toMeasurable μ (F n) ↔ ω ∈ F n :=
      ae_all_iff.2 fun n ↦ (hF n).toMeasurable_ae_eq.mem_iff
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      MeasurableSet.empty
      (As := fun n ↦ toMeasurable μ (F n)) (fun n ↦ measurableSet_toMeasurable _ _) ?_
    · simpa only [measure_toMeasurable, measure_empty] using this
    filter_upwards [hmk, h] with ω hω h
    simp only [hω, mem_empty_iff_false, iff_false]
    by_cases hf : ∃ k, ∀ m ≥ k, ω ∉ B m
    · obtain ⟨k, hk⟩ := hf
      exact eventually_atTop.2 ⟨k, fun n hn hω ↦ hk n hn hω.1⟩
    · obtain ⟨N, hN⟩ := h (e / 4) (by positivity)
      refine eventually_atTop.2 ⟨N, fun n hn hω ↦ ?_⟩
      rcases hω with ⟨hn', h1 | h1⟩
      · exact hf (by simpa using h1)
      · simp only [mem_iUnion] at h1
        obtain ⟨m, hm, hmB, hd⟩ := h1
        have hd : e / 2 ≤ dist (Y n ω) (Y m ω) := hd
        linarith [dist_triangle_right (Y n ω) (Y m ω) (I ω), hN n hn hn', hN m (hn.trans hm) hmB]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF0 (fun _ ↦ zero_le) fun n ↦
    measure_mono_ae ?_
  filter_upwards [h] with ω h hω
  obtain ⟨hn, hd⟩ : R n ω ≤ A ∧ e ≤ dist (Y n ω) (I ω) := hω
  refine ⟨hn, ?_⟩
  by_cases hf : ∃ k, ∀ m ≥ k, ω ∉ B m
  · exact .inl (by simpa using hf)
  · obtain ⟨N, hN⟩ := h (e / 2) (by positivity)
    push Not at hf
    obtain ⟨m, hm, hmB⟩ := hf (max n N)
    refine .inr (mem_iUnion₂.2 ⟨m, (le_max_left _ _).trans hm, hmB, ?_⟩)
    change e / 2 ≤ dist (Y n ω) (Y m ω)
    linarith [dist_triangle (Y n ω) (Y m ω) (I ω), hN m ((le_max_right _ _).trans hm) hmB]

/-- **Tightness gives convergence in probability.** If `(R_ν)` is tight as `ν ↓ 0` and, almost
surely, `Y_ν → I` along every sequence `ν_n → 0` on which `R_ν` is bounded, then `Y_ν → I` in
measure as `ν ↓ 0`. -/
theorem tendstoInMeasure_of_tight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ]
    (Y : ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ≥0∞) (I : Ω → ℝ)
    (hY : ∀ ν, 0 < ν → AEMeasurable (Y ν) μ) (hR : ∀ ν, 0 < ν → AEMeasurable (R ν) μ)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ), μ {ω | A < R ν ω} ≤ ε)
    (hdet : ∀ᵐ ω ∂μ, ∀ ν : ℕ → ℝ, (∀ n, 0 < ν n) → Tendsto ν atTop (𝓝 0) →
      ∀ A : ℝ≥0∞, A < ⊤ → (∀ n, R (ν n) ω ≤ A) →
        Tendsto (fun n ↦ Y (ν n) ω) atTop (𝓝 (I ω))) :
    TendstoInMeasure μ Y (𝓝[>] 0) I := by
  refine tendstoInMeasure_iff_dist.2 fun e he ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨A, hA, hAev⟩ := ht (ε / 2) (ENNReal.half_pos hε.ne')
  by_contra hcon
  obtain ⟨ν, hν, hp⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually (hAev.and self_mem_nhdsWithin))
  have hpos (n) : 0 < ν n := (hp n).2.2
  have h0 := tendsto_measure_of_bounded (μ := μ) (I := I) (A := A) (fun n ↦ hY _ (hpos n))
    (fun n ↦ hR _ (hpos n)) ?_ he
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h0 (ε / 2) (ENNReal.half_pos hε.ne')).exists
    refine (hp n).1 ((measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
      ((add_le_add (hp n).2.1 hn).trans_eq (ENNReal.add_halves ε))))
    exact (lt_or_ge A (R (ν n) ω)).imp id fun h ↦ ⟨h, hω⟩
  filter_upwards [hdet] with ω hω r hr
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, hkp⟩ := exists_seq_forall_of_frequently (frequently_atTop.2 hcon)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (hω (ν ∘ k) (fun n ↦ hpos _)
    ((tendsto_nhds_of_tendsto_nhdsWithin hν).comp hk) A hA fun n ↦ (hkp n).1) r hr).exists
  exact (hkp n).2.not_gt hn

/-- **One sequence for countably many limits in probability.** If `Y_i → g_i` in measure along `l`
for every `i ∈ ℕ`, there is one sequence `n_j → l`, inside a given set of `l`, with `Y_i(n_j) → g_i`
almost everywhere for all `i`. -/
theorem exists_seq_ae_tendsto_of_countable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [PseudoMetricSpace E] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {Y : ℕ → ι → Ω → E}
    {g : ℕ → Ω → E}
    (h : ∀ i, TendstoInMeasure μ (Y i) l (g i)) {s : Set ι} (hs : s ∈ l) :
    ∃ n : ℕ → ι, (∀ j, n j ∈ s) ∧ Tendsto n atTop l ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun j ↦ Y i (n j) ω) atTop (𝓝 (g i ω)) := by
  obtain ⟨V, hV⟩ := l.exists_antitone_basis
  have hpos (j : ℕ) : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hex (j : ℕ) : ∃ a ∈ s, a ∈ V j ∧
      ∀ i ∈ Finset.range (j + 1), μ {ω | (1 / 2 : ℝ) ^ j ≤ dist (Y i a ω) (g i ω)} ≤
        (1 / 2) ^ j := by
    have h1 := (Finset.range (j + 1)).eventually_all.2 fun i _ ↦
      ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_dist.1 (h i) _ (hpos j)) ((1 / 2) ^ j)
        (ENNReal.pow_pos (by simp) j)
    obtain ⟨a, ha, haV, has⟩ :=
      (h1.and ((eventually_mem_set.2 (hV.mem j)).and (eventually_mem_set.2 hs))).exists
    exact ⟨a, has, haV, ha⟩
  choose n hns hnV hn using hex
  refine ⟨n, hns, hV.tendsto hnV, ae_all_iff.2 fun i ↦ ?_⟩
  have hsum : ∑' j, μ {ω | (1 / 2 : ℝ) ^ (j + i) ≤ dist (Y i (n (j + i)) ω) (g i ω)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (?_ : ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j ≠ ⊤) (ENNReal.tsum_le_tsum fun j ↦
      (hn (j + i) i (by simp)).trans (pow_le_pow_right_of_le_one' (by simp) (by omega)))
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  refine (tendsto_add_atTop_iff_nat i).1 (tendsto_iff_dist_tendsto_zero.2 ?_)
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (hω.mono fun j hj ↦ (not_le.1 hj).le) ?_
  exact (tendsto_add_atTop_iff_nat i).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by
    norm_num))

end ScalarMultifractal.Forced
