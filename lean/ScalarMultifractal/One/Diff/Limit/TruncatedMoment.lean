module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Diff.Core.SevenEvents
public import ScalarMultifractal.One.Diff.Limit.Truncated
import AnomalousScaling.SecondOrder.Slopes.Data
import ScalarMultifractal.One.Blocks.FreshTest
import ScalarMultifractal.One.Diff.Core.FreshFail
import ScalarMultifractal.One.Diff.Core.TopMass
import ScalarMultifractal.One.Diff.Limit.RampMoment
import ScalarMultifractal.One.Diff.Moments.Copy

/-! # The truncated moment (Section 14.2, Step 8)

Source: `sections/14b-one.tex:563-573`. The choice of the constants of Steps 5 to 7, and the truncated bound for the
core event with the failures of Test 1 and the rare events of Claim B. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Blocks
open ScalarMultifractal.One.Diff.Core
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Limit

open Classical in
/-- The rare events of Claim B at the cell of centre `x`. -/
@[expose] def rareEvent {d : ℕ} [NeZero d] (M : ABKModel d) (γ v α : ℝ) (G : BlockGrid) (T : ℕ) (x : Vec d) :
    Set (ℤ → ShellField d) :=
  {ω | α * T / 14 < ((Finset.range T).filter fun t ↦
      ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine M G t k x ω).card} ∪
    {ω | α * T / 14 < ((Finset.range T).filter fun t ↦
      ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω).card} ∪
    {ω | α * T / 14 < ((Finset.range T).filter fun t ↦
      ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω).card}

/-- The mass at the viscosity of `M` of the cells of the level `T`, with the marks of the core event with the failures
of Test 1 and of the events `A p`. -/
@[expose] noncomputable def markedMass {d : ℕ} [NeZero d] (M : ABKModel d) (S : Set (EReal × EReal))
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (Z : Set (VectorMeasure (Vec d) (Mat d))) (γ v α β η : ℝ) (J s₀ : ℕ) (G : BlockGrid) (d₁ T : ℕ)
    (A : (Fin d → ℤ) → Set (ℤ → ShellField d)) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ p ∈ (finite_cellIndex d (G.top T - 2) (-2)).toFinset,
    viscousMeasure M ω none (cube (latticePt (G.top T - 2) p) (G.top T - 2)) *
      truncMark G d₁ T α (coreFail M γ G v (blockEvent G (freshFail M S μ hμ Z β η J s₀)))
        (A p) (latticePt (G.top T - 2) p) ω

/-- The core event with the failures of Test 1: measurability and dependence on the buffer cell. -/
private theorem coreFail_properties {d : ℕ} [NeZero d] (M : ABKModel d) (γ v : ℝ) (G : BlockGrid) {J s₀ : ℕ}
    (hJ : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) {E : ℤ → Vec d → Vec d → Set (ℤ → ShellField d)}
    (hE : ∀ j x, MeasurableSet[sigmaLE M (G.test j - s₀) (windowRegion G J s₀ j x)] (blockEvent G E j x)) :
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y →
      coreFail M γ G v (blockEvent G E) t x = coreFail M γ G v (blockEvent G E) t y) ∧
    ∀ t x, MeasurableSet[completedSigma M] (coreFail M γ G v (blockEvent G E) t x) := by
  refine ⟨coreFail_congr fun t j hj x y h ↦ ?_, fun t x ↦ exterior_le_completedSigma M _ _ _
    (measurableSet_coreFail_exterior fun j hj ↦ sigmaLE_windowRegion_le_exterior M hJ hj x _ (hE j x))⟩
  rw [blockEvent, blockEvent, cellCentre_eq_of_buf hj h (by lia), cellCentre_eq_of_buf hj h le_rfl]

/-- **The truncated moment**, with the constants of Steps 5 to 7. -/
theorem exists_truncated_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (β : ℝ) (g₀ J : ℕ), 0 < β ∧ 0 < J ∧ ∀ (b g : ℕ) (v η : ℝ), g₀ ≤ g → 0 < v → 0 < η →
    ∃ C₂ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ →
    ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
    (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
      ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
    ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
    IsWeakSeqCompact Z ∧ ∀ α : ℝ, 0 < α → ∃ M₀ : ℕ, ∀ (ν : {u : ℝ // 0 < u}) (s₀ : ℕ),
    45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ →
    let Mν := ({ M with nu := ν.1, nu_pos := ν.2 } : ABKModel d)
    ∀ (G : BlockGrid), G.b = b → G.g = g → M₀ ≤ G.M → d₁ + 4 ∣ G.M → 10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 →
    G.r ≤ G.M * G.H → ∀ T : ℕ, 1 ≤ T →
    molecularRatio Mν.nu γ cstar (-G.r - (2 * d + 1) * T * (G.M * G.H : ℕ)) ≤ (blockLength κ γ : ℝ)⁻¹ →
    (∀ t, 1 ≤ t → t < T →
      sigmaBar Mν (G.top (t + 1)) ≤ 4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar Mν (G.top t)) →
    ∃ A : (Fin d → ℤ) → Set (ℤ → ShellField d),
      (∀ p, rareEvent Mν γ v α G T (latticePt (G.top T - 2) p) ⊆ A p) ∧
      let Y := fun ω ↦ (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        markedMass Mν S μ hμ Z γ v α β η J s₀ G d₁ T A ω
      AEMeasurable Y M.P.toMeasure ∧ ∫⁻ ω, Y ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (2 * Real.sqrt C₂ * (Real.exp (100 / α) + 1)) * ENNReal.ofReal (Real.exp (-(2 * T))) := by
  obtain ⟨Ca, g₀, hCa, Ha⟩ := exists_coreFail_moment d hd hcstar hκ
  obtain ⟨β, hβ, Hf⟩ := exists_fresh_failures d hd cstar hcstar
  obtain ⟨J, hJ, Hf⟩ := Hf (Real.exp (-16)) (Real.exp_pos _)
  obtain ⟨Cr, γr, hCr, hγr, Hr⟩ := exists_ramp_moment d hd hcstar hκ
  obtain ⟨_, Ct, γt, -, hCt, hγt, Ht⟩ := exists_top_mass d hd cstar hcstar
  refine ⟨β, max g₀ 2, J, hβ, hJ, fun b g v η hg hv hη ↦ ?_⟩
  obtain ⟨γa, hγa, Ha⟩ := Ha b v hv
  obtain ⟨γf, hγf, Hf⟩ := Hf η hη
  obtain ⟨γb, hγb, Hb⟩ := exists_claimB_four d hcstar.1 hv
  obtain ⟨γh, hγh, Hh⟩ := exists_mul_log_three_le (b + g + 3)
  set C := max Ca (max Cr Ct) with hC
  refine ⟨C, min (min γa (min γf γb)) (min γh (min γr γt)), by positivity,
    fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ M hM hrot μ hμE hμ S hS half ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hla, hlf, hlb⟩, hlh, hlr, hlt⟩ := hle
  obtain ⟨Z, hZr, hZc, Hf⟩ := Hf γ hγ hlf M hM hrot μ hμE hμ S hS half
  refine ⟨Z, hZr, hZc, fun α hα ↦ ?_⟩
  have hlam : 0 ≤ 100 / α := by positivity
  obtain ⟨Ma, Ha⟩ := Ha d₁ hd₁ hd₁' γ hγ hla c₂ hc₂ g ((le_max_left _ _).trans hg) (Hh γ hlh) _ hlam
  obtain ⟨Mr, Hr⟩ := Hr d₁ hd₁ hd₁' γ hγ hlr c₂ hc₂ (b + g + 3) (by have := (le_max_right _ _).trans hg; lia)
    (Hh γ hlh) _ hlam
  obtain ⟨Mb, hMb, Hb⟩ := Hb b g α hα
  obtain ⟨_, Ht⟩ := Ht d₁ (d₁ + 4) (by lia) c₂ hc₂
  refine ⟨max Ma (max Mr Mb), ?_⟩
  intro ν s₀ hs₀ Mν G hGb hGg hMG hdvd hs hs' hr T hT hmol hσ
  simp only [max_le_iff] at hMG
  obtain ⟨hMa, hMr, hMb'⟩ := hMG
  have hMν : IsShellModel Mν γ cstar := hM
  have hrotν : IsRotationInvariant Mν := hrot
  set E := freshFail Mν S μ hμ Z β η J s₀ with hE
  have hEm (j : ℕ) (x : Vec d) :
      MeasurableSet[sigmaLE Mν (G.test j - s₀) (windowRegion G J s₀ j x)] (blockEvent G E j x) :=
    @MeasurableSet.compl _ _ (_) ((Hf ν s₀).1 _ _ _)
  obtain ⟨hF, hFm⟩ := coreFail_properties Mν γ v G hs₀ hEm
  have hcore := Ha Mν hMν hrotν G hGb hGg hMa hdvd hs hs' J s₀ hs₀ E (fun t j _ x ↦ hEm j x) (fun k r q ρ h n ↦ by
      convert (Hf ν s₀).2 hs₀ k r q ρ h n
      rfl) T hmol hσ T hT le_rfl
  have hramp := Hr Mν hMν hrotν G (by rw [BlockGrid.H, hGb, hGg]) hMr hdvd hs hs' T hmol hσ T le_rfl
  have hsqrt {a : ℝ} (ha : a ≤ C) : Real.sqrt a * Real.exp (100 / α) ≤ Real.sqrt C * Real.exp (100 / α) :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) (Real.exp_pos _).le
  let A (p : Fin d → ℤ) := toMeasurable M.P.toMeasure (rareEvent Mν γ v α G T (latticePt (G.top T - 2) p))
  have hAm (p) : MeasurableSet[completedSigma Mν] (A p) :=
    pi_le_completedSigma Mν _ (measurableSet_toMeasurable _ _)
  have hAp (p) : completedLaw Mν (A p) ≤ ENNReal.ofReal (3 * (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ))) := by
    classical
    refine (Measure.completion_apply M.P.toMeasure _).trans_le ((measure_toMeasurable _).trans_le ?_)
    refine le_trans ?_ (Hb γ Mν hMν hrotν hlb G hGb hGg hMb' hs' T (latticePt (G.top T - 2) p))
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    · refine measure_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      convert hω
  have hY := measurable_topEvent_mul_sum Mν γ c₂ d₁ (d₁ + 4) G.r G.M (L := G.top T - 2)
    (by have := G.top_le T; lia) fun p ↦ @measurable_truncMark d (completedSigma Mν) G d₁ T α _ _
      (latticePt (G.top T - 2) p) (fun t ↦ hFm t _) (hAm p)
  have hYm := NullMeasurable.aemeasurable (μ := M.P.toMeasure) hY
  refine ⟨A, fun p ↦ subset_toMeasurable _ _, hYm, ?_⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (SecondOrder.so_lintegral_completedLaw M hYm).symm.trans_le ?_
  refine lintegral_truncated_le Mν (C₂ := C) (by positivity)
    ((Ht γ hγ hlt Mν hMν hrotν).1.trans (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))))
    hlam (le_of_eq (by field_simp)) (by lia) (by lia) hT hr hF hFm (hcore.trans (ENNReal.ofReal_le_ofReal ?_))
    (hramp.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)) hAm hAp
  · exact mul_le_mul_of_nonneg_left (hsqrt (le_max_left _ _)) (by positivity)
  · exact hsqrt ((le_max_left _ _).trans (le_max_right _ _))

end ScalarMultifractal.One.Diff.Limit
