module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Fatou's lemma for open sets (`06-zero.tex`, Step 1 of the proof of Theorem 3.3)

If `Θ_i → Θ₀` almost surely along a countably generated filter and `O` is open, then
`P[Θ₀ ∈ O] ≤ liminf_i P[Θ_i ∈ O]` (Fatou for the indicators of `Θ_i ⁻¹' O`).  The paper's use: `Θ_ν → Θ₀`
in `L¹` as `ν ↓ 0`, so along a sequence `ν_j ↓ 0` a.s. (`TendstoInMeasure.exists_seq_tendsto_ae'`), and a bound
`P[Θ_ν ∈ O] ≤ b` for small `ν > 0` passes to `ν = 0`.  The sets `Θ ⁻¹' O` are assumed null measurable
(a measurable map into a Borel space gives this). -/

public section

open Filter Topology MeasureTheory

namespace QuenchedIntermittency.Common

variable {Ω V ι : Type*} [MeasurableSpace Ω]

/-- **Fatou for open sets.** If `Θ i ω → Θ₀ ω` for almost every `ω` along a countably generated filter `l`
and `O` is open, then `P (Θ₀ ⁻¹' O) ≤ liminf_l P (Θ i ⁻¹' O)`. -/
theorem qicommon_measure_open_le_liminf [TopologicalSpace V] {l : Filter ι} [l.IsCountablyGenerated] (P : Measure Ω)
    {Θ : ι → Ω → V} {Θ₀ : Ω → V} {O : Set V} (hO : IsOpen O)
    (hE : ∀ i, NullMeasurableSet (Θ i ⁻¹' O) P) (hE₀ : NullMeasurableSet (Θ₀ ⁻¹' O) P)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun i ↦ Θ i ω) l (𝓝 (Θ₀ ω))) :
    P (Θ₀ ⁻¹' O) ≤ liminf (fun i ↦ P (Θ i ⁻¹' O)) l := by
  classical
  calc P (Θ₀ ⁻¹' O) = ∫⁻ ω, (Θ₀ ⁻¹' O).indicator 1 ω ∂P := (lintegral_indicator_one₀ hE₀).symm
    _ ≤ ∫⁻ ω, liminf (fun i ↦ (Θ i ⁻¹' O).indicator (1 : Ω → ENNReal) ω) l ∂P := by
        refine lintegral_mono_ae (hconv.mono fun ω hω ↦ ?_)
        by_cases hmem : ω ∈ Θ₀ ⁻¹' O
        · refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hω.eventually (hO.mem_nhds hmem)] with i hi
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show ω ∈ Θ i ⁻¹' O from hi)]
        · simp [Set.indicator_of_notMem hmem]
    _ ≤ liminf (fun i ↦ ∫⁻ ω, (Θ i ⁻¹' O).indicator (1 : Ω → ENNReal) ω ∂P) l :=
        lintegral_liminf_le' fun i ↦ measurable_one.aemeasurable.indicator₀ (hE i)
    _ = liminf (fun i ↦ P (Θ i ⁻¹' O)) l := by simp only [lintegral_indicator_one₀ (hE _)]



end QuenchedIntermittency.Common
