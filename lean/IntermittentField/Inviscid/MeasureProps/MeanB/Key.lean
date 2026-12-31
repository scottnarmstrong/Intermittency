module

public import IntermittentField.Inviscid.MeasureProps.MeanB.Pathwise
public import IntermittentField.Inviscid.MeasureProps.Mean.Symm
import IntermittentField.Inviscid.MeasureProps.MeanB.Small
import IntermittentField.Inviscid.Uniqueness.Viscous

/-! # The means of the viscous dissipation matrix, from ABK Theorem B

`ivpropB_hB`: for a model `M` with small `γ` and every viscosity `ν`, the diagonal entries of
`A_ν := ∫_D (J^ν_0)ᵗ J^ν_0` are integrable and `|(ν/σ̄) E A_ν[a,a] - 1| ≤ C √γ |log γ|^{7/2}`
(07:282–285, with the comparison of `σM` and `σ̄` of ABK Theorem B (1.15) and `E 𝓔 ≤ ...` of (1.12)). -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- A random variable within `s 𝓔` of `s` has mean within `|s - 1| + s E 𝓔` of `1`. -/
private theorem ivpropB_mean_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X E : Ω → ℝ} {s B : ℝ} (hX : Integrable X μ) (hE : Integrable E μ)
    (hs : 0 ≤ s) (hB : ∫ ω, E ω ∂μ ≤ B) (hae : ∀ᵐ ω ∂μ, |X ω - s| ≤ s * E ω) :
    |∫ ω, X ω ∂μ - 1| ≤ |s - 1| + s * B := by
  have hg : Integrable (fun ω ↦ |s - 1| + s * E ω) μ := (integrable_const _).add (hE.const_mul s)
  have h1 : ∫ ω, X ω ∂μ - 1 = ∫ ω, (X ω - 1) ∂μ := by
    rw [integral_sub hX (integrable_const _)]
    simp
  rw [h1]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (hX.sub (integrable_const _)).abs hg
    (hae.mono fun ω h ↦ ?_)).trans ?_)
  · calc |X ω - 1| ≤ |X ω - s| + |s - 1| := by simpa using abs_add_le (X ω - s) (s - 1)
      _ ≤ _ := by linarith only [h]
  · rw [integral_add (integrable_const _) (hE.const_mul s), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith only [mul_le_mul_of_nonneg_left hB hs]

/-- The entries of the dissipation matrix are measurable in the sample. -/
theorem ivpropB_measurable_diss {d : ℕ} [NeZero d] (ν : {v : ℝ // 0 < v}) (a b : Fin d) :
    Measurable fun ω : ℤ → ShellField d ↦ ivpropA_diss ν ω a b := by
  simpa [ivpropA_diss] using ivuniq_measurable_energyIntegral ν.2 0 (f := fun _ ↦ (1 : ℝ))
    continuous_const a b

private theorem ivpropB_ratio {σ σM r : ℝ} (hσ : 0 < σ) (hr : r ≤ 1 / 2) (hr0 : 0 ≤ r)
    (h : |σM - σ| ≤ r * (σM + σ)) : σM / σ ≤ 3 ∧ |σM / σ - 1| ≤ 4 * r := by
  have h1 := (abs_le.1 h).2
  have h3 : σM ≤ 3 * σ := by nlinarith only [h1, hr, hr0, hσ]
  refine ⟨by rw [div_le_iff₀ hσ]; exact h3, ?_⟩
  rw [show σM / σ - 1 = (σM - σ) / σ by field_simp, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
  exact h.trans (by nlinarith only [h3, hr0, hσ])

/-- **Theorem B at `L = m = 0`, integrated** (07:282–285): for `γ` small, the diagonal entries of the
dissipation matrix `A_ν` are integrable and `|(ν/σ̄) E A_ν[a,a] - 1| ≤ C √γ |log γ|^{7/2}`. -/
theorem ivpropB_hB (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (ν : {v : ℝ // 0 < v}) (a : Fin d),
        Integrable (fun ω ↦ ivpropA_diss ν ω a a) M.P.toMeasure ∧
        |(ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
            ∫ ω, ivpropA_diss ν ω a a ∂M.P.toMeasure - 1| ≤
          C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) := by
  obtain ⟨γ₀, C, C', hγ₀, hC, hC', hP⟩ := ivpropB_pathwise d cstar hc
  obtain ⟨g1, hg1, hs1⟩ := ivpropB_small C
  obtain ⟨g2, hg2, hs2⟩ := ivpropB_small C'
  refine ⟨4 * C' + 6 * C, min γ₀ (min g1 g2), by positivity,
    lt_min hγ₀ (lt_min hg1 hg2), fun γ hγ hle M hM ν a ↦ ?_⟩
  have hle0 : γ ≤ γ₀ := hle.trans (min_le_left _ _)
  have hle1 : γ ≤ g1 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle2 : γ ≤ g2 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hlog, hCs, -⟩ := hs1 γ hγ hle1
  obtain ⟨-, -, hr⟩ := hs2 γ hγ hle2
  let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  obtain ⟨σM, hσ, hclose, EB, hEB0, hEBm, hmom, hae⟩ :=
    hP Mν (by rw [← hM.2.1]; rfl) (by rw [show Mν.gamma = γ from hM.1]; exact hle0)
  have hγM : Mν.gamma = γ := hM.1
  rw [hγM] at hclose hmom
  have hmom1 := hmom hlog hCs
  set σ : ℝ := sigmaBar Mν 0 with hσdef
  have hσ0 : 0 < σ := (Annealed.sigmaBar Mν 0).2
  set L : ℝ := |Real.log γ| with hL
  set μ := (Cutoff.cutoffSampleLaw Mν).toMeasure with hμ
  have hmap : μ.map (Subtype.val : Cutoff.CutoffSample d → Cutoff.ShellSeq d) = M.P.toMeasure :=
    Cutoff.map_cutoffSampleLaw_val Mν
  have emb : MeasurableEmbedding (Subtype.val : Cutoff.CutoffSample d → Cutoff.ShellSeq d) :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have hFm := ivpropB_measurable_diss ν a a
  have hr0 : 0 ≤ C' * Real.sqrt γ * L := by positivity
  obtain ⟨hs3, hs1⟩ := ivpropB_ratio hσ0 hr hr0 (by simpa [hγM] using hclose)
  have hs0 : 0 ≤ σM / σ := by positivity
  set c : ℝ := ν.1 / σ with hc'
  have hcpos : 0 < c := div_pos ν.2 hσ0
  set X : Cutoff.CutoffSample d → ℝ := fun ω ↦ c * ivpropA_diss ν ω.1 a a with hX
  have hXm : Measurable X := (hFm.comp measurable_subtype_coe).const_mul c
  have hpath : ∀ᵐ ω ∂μ, |X ω - σM / σ| ≤ σM / σ * EB ω := by
    filter_upwards [hae] with ω h
    have h := h a
    have : X ω - σM / σ = (ν.1 * ivpropA_diss ν ω.1 a a - σM) / σ := by
      simp only [hX, hc']; field_simp
    rw [this, abs_div, abs_of_pos hσ0, div_le_iff₀ hσ0]
    calc _ ≤ EB ω * σM := h
      _ = _ := by field_simp
  have hEi : Integrable EB μ := ⟨hEBm.aestronglyMeasurable, by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3))
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ Real.enorm_eq_ofReal (hEB0 ω))) ?_
    exact hmom1⟩
  have hXi : Integrable X μ := by
    refine Integrable.mono' ((integrable_const (σM / σ)).add (hEi.const_mul (σM / σ)))
      hXm.aestronglyMeasurable (hpath.mono fun ω h ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |X ω| ≤ |X ω - σM / σ| + |σM / σ| := by simpa using abs_add_le (X ω - σM / σ) (σM / σ)
      _ ≤ _ := by rw [abs_of_nonneg hs0, Pi.add_apply]; linarith only [h]
  have hFi : Integrable (fun ω ↦ ivpropA_diss ν ω a a) M.P.toMeasure := by
    rw [← hmap]
    refine emb.integrable_map_iff.2 ((hXi.const_mul c⁻¹).congr (ae_of_all _ fun ω ↦ ?_))
    simp only [hX, Function.comp_apply]
    field_simp
  refine ⟨hFi, ?_⟩
  have hint : c * ∫ ω, ivpropA_diss ν ω a a ∂M.P.toMeasure = ∫ ω, X ω ∂μ := by
    rw [← hmap, emb.integral_map, ← integral_const_mul]
  have hB0 : 0 ≤ C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3 := by positivity
  have hEB : ∫ ω, EB ω ∂μ ≤ C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3 := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB0, ofReal_integral_eq_lintegral_ofReal hEi
      (ae_of_all _ hEB0)]
    exact hmom1
  have hfin := ivpropB_mean_abs hXi hEi hs0 hEB hpath
  rw [← hint] at hfin
  have ht : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hlog
  have hL3 : L ≤ L ^ 3 * Real.sqrt L := by
    calc L ≤ L ^ 3 := le_self_pow₀ hlog (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ht
  have hL72 : L ^ (7 / 2 : ℝ) = L ^ 3 * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by linarith only [hlog])]
    norm_num
  have hq : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have h1 : C' * Real.sqrt γ * L ≤ C' * Real.sqrt γ * (L ^ 3 * Real.sqrt L) :=
    mul_le_mul_of_nonneg_left hL3 (by positivity)
  have h2 : C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3 ≤
      2 * C * Real.sqrt γ * (L ^ 3 * Real.sqrt L) := by
    have : C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3 ≤ C * (2 * Real.sqrt L) * Real.sqrt γ * L ^ 3 := by
      gcongr
      linarith only [ht]
    linarith only [this]
  calc |c * ∫ ω, ivpropA_diss ν ω a a ∂M.P.toMeasure - 1|
      ≤ |σM / σ - 1| + σM / σ * (C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3) := hfin
    _ ≤ 4 * (C' * Real.sqrt γ * L) + 3 * (C * (1 + Real.sqrt L) * Real.sqrt γ * L ^ 3) :=
        add_le_add hs1 (mul_le_mul hs3 le_rfl hB0 (by norm_num))
    _ ≤ 4 * (C' * Real.sqrt γ * (L ^ 3 * Real.sqrt L)) +
          3 * (2 * C * Real.sqrt γ * (L ^ 3 * Real.sqrt L)) := by linarith only [h1, h2]
    _ = _ := by rw [hL72]; ring

end IntermittentField
