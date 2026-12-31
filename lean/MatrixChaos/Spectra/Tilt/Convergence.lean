module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Summable $L^p$ increments give both modes of convergence used in `12-spectra.tex:86`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- For $p \ge 1$, summability of the $L^p$ increments gives convergence in $L^p$
and almost surely. Absolute summability almost surely follows by integrating the sum of the
absolute increments. -/
theorem exists_tendsto_of_tilt_summable_increments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {U : ℕ → Ω → ℝ} (hU : ∀ j, MemLp (U j) p P)
    (hΔ : ∑' j, eLpNorm (U (j + 1) - U j) p P ≠ ⊤) :
    ∃ L : Ω → ℝ, MemLp L p P ∧
      (∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun j => eLpNorm (U j - L) p P) atTop (𝓝 0) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let u (j : ℕ) := (hU j).toLp (U j)
  let δ (j : ℕ) := u (j + 1) - u j
  let D (j : ℕ) : Ω → ℝ := U (j + 1) - U j
  have hd (j : ℕ) : eLpNorm (D j) p P = ‖δ j‖ₑ := by
    rw [Lp.enorm_def]
    have he : (δ j : Ω → ℝ) =ᵐ[P] D j :=
      (Lp.coeFn_sub (u (j + 1)) (u j)).trans
        ((hU (j + 1)).coeFn_toLp.sub (hU j).coeFn_toLp)
    exact eLpNorm_congr_ae he.symm
  have hsumδ : ∑' j, ‖δ j‖ₑ ≠ ⊤ := by
    change (∑' j, eLpNorm (D j) p P) ≠ ⊤ at hΔ
    simpa only [hd] using hΔ
  have hδ : Summable δ := Summable.of_enorm (f := δ) hsumδ
  let l : Lp ℝ p P := ∑' j, δ j
  have ht : Tendsto u atTop (𝓝 (l + u 0)) := by
    have hls : HasSum δ l := hδ.hasSum
    have H : Tendsto (fun n => ∑ j ∈ Finset.range n, δ j) atTop (𝓝 l) :=
      hls.tendsto_sum_nat
    have H' : Tendsto (fun n => u n - u 0) atTop (𝓝 l) :=
      H.congr (fun n => Finset.sum_range_sub u n)
    exact (H'.add_const (u 0)).congr (fun n => sub_add_cancel (u n) (u 0))
  let L : Ω → ℝ := ↑(l + u 0)
  have hL : MemLp L p P := Lp.memLp _
  have htL : Tendsto (fun j => eLpNorm (U j - L) p P) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU L hL).mp
      (by simpa only [L, Lp.toLp_coeFn] using ht)
  let W (j : ℕ) (ω : Ω) : ℝ≥0∞ := ‖D j ω‖ₑ
  have hm (j : ℕ) : AEMeasurable (W j) P :=
    ((hU (j + 1)).sub (hU j)).aestronglyMeasurable.enorm
  have hle (j : ℕ) : (∫⁻ ω, W j ω ∂P) ≤ eLpNorm (D j) p P := by
    rw [← eLpNorm_one_eq_lintegral_enorm ((hU (j + 1)).sub (hU j)).aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  have hsum : ∀ᵐ ω ∂P, ∑' j, W j ω < ⊤ := by
    apply ae_lt_top' (AEMeasurable.tsum hm)
    rw [lintegral_tsum hm]
    exact ((ENNReal.tsum_le_tsum hle).trans_lt hΔ.lt_top).ne
  have hlim : ∀ᵐ ω ∂P, ∃ y : ℝ, Tendsto (fun j => U j ω) atTop (𝓝 y) := by
    filter_upwards [hsum] with ω hω
    have hsω : Summable (fun j => D j ω) := Summable.of_enorm (f := fun j => D j ω) hω.ne
    refine ⟨(∑' j, D j ω) + U 0 ω, ?_⟩
    have H := hsω.hasSum.tendsto_sum_nat
    have H' : Tendsto (fun n => U n ω - U 0 ω) atTop (𝓝 (∑' j, D j ω)) :=
      H.congr (fun n => Finset.sum_range_sub (fun j => U j ω) n)
    exact (H'.add_const (U 0 ω)).congr (fun n => sub_add_cancel (U n ω) (U 0 ω))
  obtain ⟨L', _, hL'⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun j => (hU j).aestronglyMeasurable) hlim
  have he := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun j => (hU j).aestronglyMeasurable) hL')
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp).ne' htL)
  exact ⟨L, hL, (hL'.and he).mono fun ω ⟨htω, heω⟩ => heω ▸ htω, htL⟩

end MatrixChaos.Spectra
