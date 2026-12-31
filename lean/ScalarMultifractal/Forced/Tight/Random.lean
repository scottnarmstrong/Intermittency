module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
import MatrixChaos.Spectra.Tilt.RandomMeasure
import ScalarMultifractal.Forced.Tight.InMeasure
import ScalarMultifractal.Forced.Tight.Vague

/-!
# The random limit measure

`sections/14-forced.tex:47-55` (Lemma 13.1(b),(c)), without the equation: random measures `τ_ν` of
bounded mass whose integrals of each `χ ∈ C_c^∞(ℝ^d)` converge in probability as `ν ↓ 0` have a
random limit measure, and the convergence is almost sure for all `χ` at once along one sequence
`ν_n > 0`, `ν_n → 0`, chosen before the sample.
-/

public section

open MeasureTheory Filter Topology Set Homogenization
open scoped ENNReal CompactlySupported

namespace ScalarMultifractal.Forced

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mass of every Borel set is measurable for the completed law (`AEMeasurable`), if the
integrals of `C_c^∞` functions are. -/
theorem aemeasurable_measure_of_smooth {σ : Ω → Measure (Vec d)}
    (hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (σ ω))
    (hσ : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      AEMeasurable (fun ω ↦ ∫ x, χ x ∂σ ω) P)
    {B : Set (Vec d)} (hB : MeasurableSet B) : AEMeasurable (fun ω ↦ σ ω B) P := by
  classical
  let σ' (ω : Ω) : Measure (Vec d) := if IsFiniteMeasure (σ ω) then σ ω else 0
  have hfin' (ω) : IsFiniteMeasure (σ' ω) := by
    by_cases h : IsFiniteMeasure (σ ω)
    · simpa only [σ', ite_eq_left h] using h
    · simp only [σ', ite_eq_right h]; infer_instance
  have heq : ∀ᵐ ω ∂P, σ' ω = σ ω := hfin.mono fun ω h ↦ ite_eq_left h
  have hC (f : C_c(Vec d, ℝ)) : AEMeasurable (fun ω ↦ ∫ x, f x ∂σ' ω) P := by
    choose φ hφ hφc hφf using fun k : ℕ ↦ exists_smooth_compactlySupported_near f.continuous
      f.hasCompactSupport
      (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun k ω ↦ ∫ x, φ k x ∂σ' ω)
      (fun k ↦ (hσ (φ k) (hφ k) (hφc k)).congr (heq.mono fun ω h ↦ by simp only [h]))
        (.of_forall fun ω ↦ ?_)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦
      abs_integral_sub_le_of_near (hφ k).continuous (hφc k) f.continuous f.hasCompactSupport
        (hφf k)) ?_)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((σ' ω).real univ)
  have hm : Measurable (fun ω : NullMeasurableSpace Ω P ↦ σ' ω) :=
    MatrixChaos.Spectra.measurable_locallyFiniteMeasure_of_tests
      (fun ω ↦ have := hfin' ω; inferInstance)
      fun f ↦ (hC f).nullMeasurable.measurable'
  have h0 : NullMeasurable (fun ω ↦ σ' ω B) P := (Measure.measurable_coe hB).comp hm
  exact h0.aemeasurable.congr (heq.mono fun ω h ↦ by simp only [h])

/-- **The random limit measure.** Let `τ_ν`, `ν > 0`, be random measures on `ℝ^d` of mass at most
`C < ∞` such that `∫ χ dτ_ν` converges in probability as `ν ↓ 0` for every `χ ∈ C_c^∞`. Then there
are a random measure `σ` of mass at most `C`, whose values on Borel sets are measurable for the
completed law, with `∫ χ dτ_ν → ∫ χ dσ` in probability, and one sequence `ν_n > 0`, `ν_n → 0`, along
which almost surely `∫ χ dτ_{ν_n} → ∫ χ dσ` for all continuous `χ` with compact support. -/
theorem exists_randomLimit {C : ℝ≥0∞} (hC : C < ⊤) (τ : ℝ → Ω → Measure (Vec d))
    (hτ : ∀ᵐ ω ∂P, ∀ ν, 0 < ν → τ ν ω univ ≤ C)
    (hm : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → ∀ ν, 0 < ν →
      AEMeasurable (fun ω ↦ ∫ x, χ x ∂τ ν ω) P)
    (hlim : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∃ I : Ω → ℝ, TendstoInMeasure P (fun ν ω ↦ ∫ x, χ x ∂τ ν ω) (𝓝[>] 0) I) :
    ∃ σ : Ω → Measure (Vec d), (∀ ω, σ ω univ ≤ C) ∧
      (∀ B, MeasurableSet B → AEMeasurable (fun ω ↦ σ ω B) P) ∧
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure P (fun ν ω ↦ ∫ x, χ x ∂τ ν ω) (𝓝[>] 0) (fun ω ↦ ∫ x, χ x ∂σ ω)) ∧
      ∃ ν : ℕ → ℝ, (∀ n, 0 < ν n) ∧ Tendsto ν atTop (𝓝 0) ∧
        ∀ᵐ ω ∂P, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
          Tendsto (fun n ↦ ∫ x, χ x ∂τ (ν n) ω) atTop (𝓝 (∫ x, χ x ∂σ ω)) := by
  classical
  obtain ⟨X, hX, hXlim⟩ := exists_vagueTests d
  choose I hI using fun i ↦ hlim (X i) (hX i).1 (hX i).2
  obtain ⟨ν, hν, hν0, hae⟩ := exists_seq_ae_tendsto_of_countable hI self_mem_nhdsWithin
  have hex (ω : Ω) : ∃ ρ : Measure (Vec d), ρ univ ≤ C ∧
      ((∀ ν, 0 < ν → τ ν ω univ ≤ C) →
        (∀ i, Tendsto (fun n ↦ ∫ x, X i x ∂τ (ν n) ω) atTop (𝓝 (I i ω))) →
        ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
          Tendsto (fun n ↦ ∫ x, χ x ∂τ (ν n) ω) atTop (𝓝 (∫ x, χ x ∂ρ))) := by
    by_cases h : (∀ ν, 0 < ν → τ ν ω univ ≤ C) ∧
        ∀ i, Tendsto (fun n ↦ ∫ x, X i x ∂τ (ν n) ω) atTop (𝓝 (I i ω))
    · obtain ⟨ρ, h1, h2⟩ := hXlim atTop hC (fun n ↦ τ (ν n) ω)
        (fun n ↦ h.1 _ (hν n)) fun i ↦ ⟨_, h.2 i⟩
      exact ⟨ρ, h1, fun _ _ ↦ h2⟩
    · exact ⟨0, by simp, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose σ hσC hσ using hex
  have hconv : ∀ᵐ ω ∂P, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Tendsto (fun n ↦ ∫ x, χ x ∂τ (ν n) ω) atTop (𝓝 (∫ x, χ x ∂σ ω)) := by
    filter_upwards [hτ, hae] with ω h1 h2 using hσ ω h1 h2
  refine ⟨σ, hσC, fun B hB ↦ ?_, fun χ hχ hχc ↦ ?_, ν, hν, tendsto_nhds_of_tendsto_nhdsWithin hν0,
    hconv⟩
  · exact aemeasurable_measure_of_smooth (.of_forall fun ω ↦ ⟨(hσC ω).trans_lt hC⟩) (fun χ hχ hχc ↦
      aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ hm χ hχ hχc (ν n) (hν n))
        (hconv.mono fun ω h ↦ h χ hχ.continuous hχc)) hB
  · obtain ⟨J, hJ⟩ := hlim χ hχ hχc
    obtain ⟨n, hn, hnJ⟩ := (hJ.comp hν0).exists_seq_tendsto_ae
    refine hJ.congr_right ?_
    filter_upwards [hnJ, hconv] with ω h1 h2
    exact tendsto_nhds_unique h1 ((h2 χ hχ.continuous hχc).comp hn.tendsto_atTop)

end ScalarMultifractal.Forced
