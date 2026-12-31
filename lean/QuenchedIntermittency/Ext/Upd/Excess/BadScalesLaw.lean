module

public import QuenchedIntermittency.Ext.Upd.Excess.BadScales
public import AnomalousScaling.Frozen.Defs.IsShellModel
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! # The bad-scale count under the shell law

The count is extended by one outside the full-measure cutoff carrier. Its
bounds and tail are the bad-scale clauses of Lemma 10.7.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.Regularity
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Transfer the count and tail while retaining the count's value on every cutoff sample. -/
theorem badScales_shellLaw (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∃ Cstar' cstar' γ₀ : ℝ, 0 < Cstar' ∧ 0 < cstar' ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
        ∀ (n m : ℤ), n + 4 ≤ m → ∀ z : Vec d,
          ∃ B : (ℤ → ShellField d) → ℕ, Measurable B ∧
            (∀ ω : Cutoff.CutoffSample d, B ω.val = (stepThreeBadSet M δ (n + 2) m z ω).card + 1) ∧
            (∀ ω, 1 ≤ B ω ∧ (B ω : ℤ) ≤ m - n - 1) ∧
            ∀ θ : ℝ, Cstar' * γ ≤ θ → θ ≤ 1 →
              M.P.toMeasure {ω | θ * ((m - n - 2 : ℤ) : ℝ) ≤ (B ω : ℝ) - 1} ≤
                ENNReal.ofReal (6 * Real.exp (-(cstar' * θ * ((m - n - 2 : ℤ) : ℝ) / (2 * γ)))) := by
  classical
  obtain ⟨Cstar', cstar', γ₀, hC, hc, hγ₀, hcount⟩ := exists_badScales_count d cstar hcstar δ hδ
  refine ⟨Cstar', cstar', γ₀, hC, hc, hγ₀, ?_⟩
  intro γ hγ M hM n m hnm z
  let count (ω : Cutoff.CutoffSample d) := (stepThreeBadSet M δ (n + 2) m z ω).card + 1
  obtain ⟨hm, hbounds, htail⟩ := hcount M hM.2.1 (hM.1 ▸ hγ) n m hnm z
  let f : Cutoff.CutoffSample d → (ℤ → ShellField d) := Subtype.val
  have hf : MeasurableEmbedding f :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  let B := Function.extend f count (fun _ ↦ 1)
  have he (ω : Cutoff.CutoffSample d) : B (f ω) = count ω :=
    hf.injective.extend_apply _ _ _
  have hB : Measurable B := hf.measurable_extend hm measurable_const
  refine ⟨B, hB, he, ?_, ?_⟩
  · intro ω
    by_cases hω : ω ∈ Set.range f
    · obtain ⟨ω', rfl⟩ := hω
      rw [he]
      exact hbounds ω'
    · have h : B ω = 1 := Function.extend_apply' _ _ _ (by simpa only [Set.mem_range] using hω)
      rw [h]
      exact ⟨le_rfl, by norm_cast; omega⟩
  · intro θ hθ hθ'
    have hset : MeasurableSet {ω | θ * ((m - n - 2 : ℤ) : ℝ) ≤ (B ω : ℝ) - 1} :=
      measurableSet_le measurable_const ((show Measurable (fun k : ℕ ↦ (k : ℝ)) from measurable_of_countable _).comp hB |>.sub
        measurable_const)
    rw [← Cutoff.map_cutoffSampleLaw_val M, Measure.map_apply hf.measurable hset]
    have hpre : f ⁻¹' {ω | θ * ((m - n - 2 : ℤ) : ℝ) ≤ (B ω : ℝ) - 1} =
        {ω | θ * ((m - n - 2 : ℤ) : ℝ) ≤ (count ω : ℝ) - 1} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, he]
    rw [hpre, ← hM.1]
    exact htail θ (hM.1 ▸ hθ) hθ'

end QuenchedIntermittency
