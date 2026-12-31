module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import AnomalousScaling.Exports.LagrangianP2QTail
import QuenchedIntermittency.Ext.Upd.Excess.TranslatedSeries
import QuenchedIntermittency.Ext.Upd.Excess.ShellRemainders
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling

/-! # The cap and annular bound for the excess coefficients

On a good scale use the supremum of the flux-corrected errors over the upper
cutoffs. Proposition 4.2 of ABK26 bounds this supremum by both a deterministic
cap and the annular decomposition.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.GoodEvents Algsuperdiff.Section4.Provider.Regularity
open Algsuperdiff.Section4.Provider.MinimalScale Algsuperdiff.Probability
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Both coefficient bounds under the cutoff law, before multiplying by the
dimensional constant in the one-step contraction. -/
theorem stepOneEpsJ_boundedShell (d : ℕ) {cstar : ℝ} (hc : 0 < cstar)
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∃ Ccap C₂ γ₀ : ℝ, 0 < Ccap ∧ 0 < C₂ ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ M0 : ℝ, 0 < M0 →
          (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
          ∀ (j : ℤ) (z : Vec d), ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
            stepOneEpsJ M j z δ ω ≤ min (ENNReal.ofReal (Ccap * stepOneEp δ))
              (ENNReal.ofReal (C₂ * (1 + M0) * Real.sqrt M.gamma) + ENNReal.ofReal C₂ *
                ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * i)) *
                  annulusError M (j - i) z ω.val) := by
  obtain ⟨Ccap, hCcap, hcap⟩ := ae_stepOneEpsJ_le d
  obtain ⟨D, hD, hdec⟩ := exists_dDecomposition_absorbed d
  let s : {s : ℝ // 0 < s} := ⟨stepOneSEighth, stepOneSEighth_pos⟩
  let A := (s : ℝ) ^ (3 / 2 : ℝ) * cstar ^ 2 * stepOneEp δ
  have hep := stepOneEp_mem_Ioc hδ
  have hA : 0 < A := mul_pos (mul_pos (Real.rpow_pos_of_pos s.2 _) (sq_pos_of_pos hc)) hep.1
  let K := (Real.sqrt cstar)⁻¹ * (s : ℝ)⁻¹ *
    (geomTailConst (3 / 4) + (3 : ℝ) ^ ((s : ℝ) / 4) * geomTailConst ((s : ℝ) / 4) ^ 2)
  let R := cstar⁻¹ * ((Real.sqrt (s : ℝ)) ^ 7)⁻¹
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_nonneg.mpr s.property.le))
      (add_nonneg (geomTailConst_pos (by norm_num : (0 : ℝ) < 3 / 4)).le (by positivity))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let C₂ := D * (1 + Real.sqrt (s : ℝ) + K + R)
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  let γ₀ := min (1 / 256) (min ((A / 64) ^ (4 / 3 : ℝ))
    (min (Ccap⁻¹ * cstar ^ 10) (D⁻¹ ^ 10 * cstar ^ 10)))
  have hs : (s : ℝ) ≤ 1 / 4 := by norm_num [s, stepOneSEighth_eq]
  refine ⟨Ccap, C₂, γ₀, hCcap, hC₂, lt_min (by norm_num)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))), ?_⟩
  intro M hM hγ M0 hM0 hbound j z
  have hγsmall := hγ.trans (min_le_left _ _)
  have hthreshold := (hγ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hreg := (hγ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hlog := gamma_log_sq_le_of_le_threshold M.shellPrefix.gamma_pos
    (M.shellPrefix.gamma_le_quarter.trans (by norm_num)) hA hthreshold
  have hcapped := hcap M (hM ▸ ((le_min_iff.mp hreg).1)) hγsmall δ hδ (hM ▸ hlog) j z
  have hdecomp := hdec M (hM ▸ (le_min_iff.mp hreg).2) s
    (stepOneSEighth_mem_Icc hγsmall).1 hs j
  have hmap := (measurePreserving_translateCutoffSample M z).quasiMeasurePreserving
  have hglob := ae_shellSize_le_of_bounded M hbound
  have hval : MeasurePreserving (Subtype.val : Cutoff.CutoffSample d → (ℤ → ShellField d))
      (Cutoff.cutoffSampleLaw M).toMeasure M.P.toMeasure :=
    ⟨measurable_subtype_coe, Cutoff.map_cutoffSampleLaw_val M⟩
  have hs₀ : s = ⟨1 / 32, by norm_num⟩ := Subtype.ext stepOneSEighth_eq
  have hser : (fun ω : Cutoff.CutoffSample d ↦
      annularHalfSum M s j (Cutoff.translateCutoffSample z ω)) =ᵐ[(Cutoff.cutoffSampleLaw M).toMeasure]
      fun ω ↦ ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * i)) *
        annulusError M (j - i) z ω.val :=
    hs₀ ▸ annularHalfSum_ae_eq_annulusError_series M z j
  filter_upwards [hcapped, hmap.ae hdecomp, hmap.ae (hval.quasiMeasurePreserving.ae hglob), hser]
    with ω hcapω hdecω hglobω hserω
  refine le_min hcapω ?_
  rw [stepOneEpsJ]
  by_cases hgood : ω ∈ Algsuperdiff.Frozen.Section4.goodEventAt M (cgEllipLowerConstant d)
      j z s (stepOneEp δ)
  · rw [Set.indicator_of_mem hgood]
    have hgood' := goodEventAt_mono_ep M (cgEllipLowerConstant d) j z s hep.1.le
      (hep.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hgood
    rw [goodEventAt_eq_preimage] at hgood'
    have hmem : Cutoff.translateCutoffSample z ω ∈ goodEventBase M (cgEllipLowerConstant d) j s 1 :=
      hgood'
    rw [Set.indicator_of_mem hmem, dOne, Set.indicator_of_mem hmem, hserω] at hdecω
    let ω' := Cutoff.translateCutoffSample z ω
    have hterms := annular_shell_terms_le_of_shellSize M s j ω' hM0.le hglobω
    have hterms' : dTwo M s j ω' + dThree M s j ω' ≤
        ENNReal.ofReal (K * M0 * Real.sqrt M.gamma) := by
      refine hterms.trans_eq ?_
      dsimp only [K]
      rw [hM]
      congr 1
      ring
    refine hdecω.trans ?_
    dsimp only [ω'] at hterms'
    rw [add_assoc (_ * _), add_assoc (_ * _) (dTwo M s j _ + dThree M s j _),
      show (Disorder.cstar M)⁻¹ * ((Real.sqrt (s : ℝ)) ^ 7)⁻¹ * Real.sqrt M.gamma =
        R * Real.sqrt M.gamma by dsimp only [R]; rw [hM]]
    refine (mul_le_mul_right (add_le_add le_rfl (add_le_add hterms' le_rfl)) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add, ← mul_assoc,
      ← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_mul hD.le, add_comm]
    apply add_le_add
    · apply ENNReal.ofReal_le_ofReal
      dsimp only [C₂]
      have h₀ : 0 ≤ Real.sqrt M.gamma := Real.sqrt_nonneg _
      have h₁ : 0 ≤ Real.sqrt (s : ℝ) := Real.sqrt_nonneg _
      have hcoef : K * M0 + R ≤ (1 + Real.sqrt (s : ℝ) + K + R) * (1 + M0) := by
        nlinarith only [h₁, hK, hR, hM0,
          mul_nonneg h₁ hM0.le, mul_nonneg hR hM0.le]
      calc
        _ = D * ((K * M0 + R) * Real.sqrt M.gamma) := by ring
        _ ≤ D * ((1 + Real.sqrt (s : ℝ) + K + R) * (1 + M0) * Real.sqrt M.gamma) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef h₀) hD.le
        _ = _ := by ring
    · apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _)
      dsimp only [C₂]
      apply mul_le_mul_of_nonneg_left _ hD.le
      linarith only [hK, hR]
  · rw [Set.indicator_of_notMem hgood]
    exact zero_le

end QuenchedIntermittency
