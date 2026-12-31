module

public import AZCondensed.Local.Localized.Witness
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The common witness on the completed environment law. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Local

/-- The extended witness transfers from the cutoff sample subtype to its finite
real version on the completed ambient law. -/
theorem localizedWitness_on_completion {d : ℕ} (M : ABKModel d) (z : Vec d) (K : ℤ)
    (a γ : ℝ) (ha : 0 ≤ a) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hm : (∫⁻ ω, (localizedWitness M z K a γ ω) ^ q
      ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤ 2) :
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
      Measurable D ∧ (∫⁻ ω, ENNReal.ofReal (D ω) ^ p ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
        ∃ h : Cutoff.LowerTailGood ω, localizedWitness M z K a γ ⟨ω, h⟩ ≠ ⊤ ∧
          D ω = (localizedWitness M z K a γ ⟨ω, h⟩).toReal := by
  classical
  let μ := M.P.toMeasure
  let ν := (Cutoff.cutoffSampleLaw M).toMeasure
  let Z := localizedWitness M z K a γ
  let D (ω : ℤ → ShellField d) : ℝ :=
    if h : Cutoff.LowerTailGood ω then (Z ⟨ω, h⟩).toReal else 1
  let ι : Cutoff.CutoffSample d → (ℤ → ShellField d) := Subtype.val
  have hι : MeasurableEmbedding ι :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have hmap : Measure.map ι ν = μ := Cutoff.map_cutoffSampleLaw_val M
  have hcomp (ω : Cutoff.CutoffSample d) : D (ι ω) = (Z ω).toReal := by
    exact dite_eq_left ω.2
  have hZ := aemeasurable_localizedWitness M z K a γ
  have hD : AEMeasurable D μ := by
    rw [← hmap, hι.aemeasurable_map_iff]
    exact hZ.ennreal_toReal.congr (ae_of_all _ fun ω ↦ (hcomp ω).symm)
  have hfinite : ∀ᵐ ω ∂ν, Z ω ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hZ.pow_const q) (ne_top_of_le_ne_top (by norm_num) hm)] with ω hw
    exact fun h ↦ hw.ne ((ENNReal.rpow_eq_top_iff_of_pos (hp.trans_le hpq)).2 h)
  have hD1 (ω : Cutoff.CutoffSample d) (hw : Z ω ≠ ⊤) : 1 ≤ D (ι ω) := by
    rw [hcomp, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hw (one_le_localizedWitness M z K ha ω)
  have hgood : ∀ᵐ ω ∂μ, 1 ≤ D ω ∧
      ∃ h : Cutoff.LowerTailGood ω, Z ⟨ω, h⟩ ≠ ⊤ ∧ D ω = (Z ⟨ω, h⟩).toReal := by
    rw [← hmap, hι.ae_map_iff]
    exact hfinite.mono fun ω hw ↦ ⟨hD1 ω hw, ω.2, hw, hcomp ω⟩
  have hm' : (∫⁻ ω, ENNReal.ofReal (D ω) ^ p ∂μ) ≤ 2 := by
    rw [← (show MeasurePreserving ι ν μ from ⟨hι.measurable, hmap⟩).lintegral_comp_emb hι]
    refine (lintegral_mono_ae (hfinite.mono fun ω hw ↦ ?_)).trans hm
    rw [hcomp, ENNReal.ofReal_toReal hw]
    exact ENNReal.rpow_le_rpow_of_exponent_le (one_le_localizedWitness M z K ha ω) hpq
  let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (D ω) ^ p
  have hF : AEMeasurable F μ := hD.ennreal_ofReal.pow_const p
  let I : NullMeasurableSpace (ℤ → ShellField d) μ → (ℤ → ShellField d) := id
  have hi : Measurable I :=
    (measurable_id : Measurable (id : (ℤ → ShellField d) → (ℤ → ShellField d))).nullMeasurable.measurable'
  have hid : MeasurePreserving I μ.completion μ := by
    refine ⟨hi, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hi hs]
    rfl
  refine ⟨D, hD.nullMeasurable.measurable', ?_, hgood⟩
  change (∫⁻ ω, F ω ∂μ.completion) ≤ 2
  rw [lintegral_congr_ae (show F =ᵐ[μ.completion] hF.mk F from hF.ae_eq_mk)]
  change (∫⁻ ω, hF.mk F (I ω) ∂μ.completion) ≤ 2
  rw [hid.lintegral_comp hF.measurable_mk, lintegral_congr_ae hF.ae_eq_mk.symm]
  exact hm'

end AZCondensed.Local
