module

public import SpontaneousStochasticity.Omit.EnergyAtWidth
public import SpontaneousStochasticity.Omit.RemainderAtWindow
import SpontaneousStochasticity.Omit.PairingPatchEnergy
import SpontaneousStochasticity.Omit.LocalPairWindow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The two signed remainders for the actual stationary fields -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing PairingScaling Grad Blocks Diffstat
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Compare Interfaces.Energy Compare Algsuperdiff.Section4.Support
open scoped ENNReal

/-- At the prescribed widths, the forward difference against the
adjoint affine term and the adjoint difference against the full
forward term are both small. The factor `ν` is part of each pairing. -/
theorem exists_omission_signed_remainders (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let h := blockWidth c1 γ
          let h₀ := omissionLowerWidth d Chom eps γ
          let n := m + omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉
          let k := n - m
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ {ρ : ℝ} (hk : IsStationarySkewField P
            (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ),
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
          ∀ (φ : ℝ → ℝ) (_hext : ∀ t ≥ 0, φ t = ψ t) (hc : Continuous φ)
            (hp : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ t ≥ 1, φ t = 0),
          let Fn := fun adjoint => stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
          let Fᵢ := fun adjoint (i : Fin d) => stationaryCorrection hP
            (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint)
            ν (basisVec i)
          let G := fun adjoint : Bool =>
            let s : ℝ := if adjoint then -1 else 1
            comparisonCorrector hP ν m h h₀ hd hc hp hz s (by cases adjoint <;> simp [s]) e
          let p := fun adjoint ω => (HilbertVec.ofVec e + omissionBoxAverage hP (n + 2) (G adjoint) ω).toVec
          let g := fun adjoint => blockGradientRealization e (Fn adjoint)
          let ga := fun adjoint => omissionAffineGradient (p adjoint) (Fᵢ adjoint)
          let gr := fun adjoint ω x => g adjoint ω x - ga adjoint ω x
          let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
          let I := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1))
          let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
          let σ : ℝ := effectiveDiffusivity P hP m ν
          ∀ (χ : Vec d → ℝ) (T : Finset (Fin d → ℤ)) (χl : (Fin d → ℤ) → Vec d → ℝ) (Bφ : ℝ),
            0 ≤ Bφ → tsupport χ ⊆ U → (∀ x, χ x = ∑ l ∈ T, χl l x) →
            (T.card : ℝ) ≤ (7 : ℝ) ^ d * (((3 : ℝ) ^ k) ^ d) →
            (∀ l ∈ T, ContDiff ℝ 1 (χl l) ∧ HasCompactSupport (χl l) ∧
              tsupport (χl l) ⊆ openCube (z l) ((3 : ℝ) ^ m) ∧
              pairingTestSize m (χl l) ≤ ENNReal.ofReal Bφ ∧ openCube (z l) ((3 : ℝ) ^ (m + 2)) ⊆ I) →
            let f₁ := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (gr false ω x) (ga true ω x))
            let f₂ := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (gr true ω x) (g false ω x))
            let R := ENNReal.ofReal (σ * C * Bφ * eps * Real.sqrt γ) * localPairingFourthMoment hP Creg m ν
            Integrable f₁ P.toMeasure ∧ ENNReal.ofReal |∫ ω, f₁ ω ∂P.toMeasure| ≤ R ∧
            Integrable f₂ P.toMeasure ∧ ENNReal.ofReal |∫ ω, f₂ ω ∂P.toMeasure| ≤ R := by
  classical
  obtain ⟨CE, hCE, HE⟩ :=
    exists_omission_energy_at_width d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom ψ hψ
  obtain ⟨gA, KA, hgA, _, hKA, HA⟩ := exists_omission_affine_energy d cstar hcstar
  obtain ⟨gN, KN, hgN, _, hKN, HN⟩ := exists_omission_neutral_patch_energy d cstar hd hcstar Creg K1 cH hreg hconstants
  obtain ⟨_, gG, _, hgG, _, HG⟩ := exists_omission_comparison_at_width d cstar hd hcstar ψ hψ
  obtain ⟨gL, CL, hgL, _, hCL, HL⟩ := exists_omission_remainder_at_window d cstar hcstar Creg hreg
  let KA' := (d : ℝ) * ((4 / 3 : ℝ) * KA)
  let K := max KA' KN
  have hK : 0 < K := hKN.trans_le (le_max_right _ _)
  let C := CL * (K + CE) * (2 * CE)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro eps heps
  obtain ⟨gE, hgE, hgE32, HE⟩ := HE eps heps
  refine ⟨min gE (min gA (min gN (min gG gL))), lt_min hgE (lt_min hgA (lt_min hgN (lt_min hgG hgL))),
    (min_le_left _ _).trans hgE32, ?_⟩
  intro γ hγ hR P hP ν m c1 h h₀ n k hblock ρ hk e he φ hext hcφ hpφ hzφ Fn Fᵢ G p g ga gr U I z σ χ T χl Bφ hBφ
    hχ hsum hcard hφ f₁ f₂ R
  have hγE := hγ.trans (min_le_left _ _)
  have hg₁ := hγ.trans (min_le_right _ _)
  have hγA := hg₁.trans (min_le_left _ _)
  have hg₂ := hg₁.trans (min_le_right _ _)
  have hγN := hg₂.trans (min_le_left _ _)
  have hg₃ := hg₂.trans (min_le_right _ _)
  have hγG := hg₃.trans (min_le_left _ _)
  have hγL := hg₃.trans (min_le_right _ _)
  have hg32 := hγE.trans hgE32
  have hβ : Creg * Real.sqrt γ ≤ 1 :=
    ((le_add_of_nonneg_right hR.1.le).trans hR.2.2.1).trans (by norm_num)
  have hγ1 : γ ≤ 1 := hg32.trans (by norm_num)
  have hsqrt : Real.sqrt γ ≤ 1 := (Real.sqrt_le_sqrt hγ1).trans_eq Real.sqrt_one
  have hδ₁ : eps * Real.sqrt γ ≤ 1 := (mul_le_of_le_one_right heps.1.le hsqrt).trans
    (heps.2.trans (by norm_num))
  obtain ⟨hm, ha, _, hb⟩ := omission_moving_scales hChom.1 hR hg32 ν m hblock
  have hk₀ : 0 ≤ k := sub_nonneg.mpr (hm.trans ha)
  have hnk : m + k = n := by dsimp only [k]; omega
  let δ := eps * Real.sqrt γ
  have hδ : 0 ≤ δ := mul_nonneg heps.1.le (Real.sqrt_nonneg γ)
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 2))
  let V := fun l => openCube (z l) ((3 : ℝ) ^ (m + 2))
  have hg (adjoint : Bool) : Measurable (Function.uncurry (g adjoint)) :=
    omission_measurable_block_gradient e (Fn adjoint)
  have hga (adjoint : Bool) : Measurable (Function.uncurry (ga adjoint)) :=
    omission_measurable_affine_gradient ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable.comp
      (measurable_const.add (Lp.stronglyMeasurable (omissionBoxAverage hP (n + 2) (G adjoint))).measurable))
      (Fᵢ adjoint)
  have hgr (adjoint : Bool) : Measurable (Function.uncurry (gr adjoint)) := (hg adjoint).sub (hga adjoint)
  have hp := omission_pairing_slope_coordinates hP (n + 2) e he (G true)
    (HG γ c1 Chom eps hR.1 hγG heps P hP ν m hb e he true φ hext hcφ hpφ hzφ).1
    (HG γ c1 Chom eps hR.1 hγG heps P hP ν m hb e he true φ hext hcφ hpφ hzφ).2.1
  have hyA (l : Fin d → ℤ) := HA γ hR.1 hγA P hP ν m (m + 2) (by omega) (z l) true (p true) (4 / 3)
    (by norm_num) hp
  choose YA hYA hYAn hYApt using hyA
  let YN := fun l ω => blockNormalizedEnergy ν σ (V l) (g false ω)
  have hYN (l : Fin d → ℤ) : MemLp (YN l) 8 P.toMeasure ∧
      eLpNorm (YN l) 8 P.toMeasure ≤ ENNReal.ofReal K := by
    have H := HN γ hγN hR P hP ν m c1 h₀ hblock hk e he false (z l)
    exact ⟨H.1, H.2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  obtain ⟨M, D, _, hM, hMn, hD, hDn, _, _, hpt⟩ := HE γ hγE hR P hP ν m c1 hblock hk e he false φ hext hcφ hpφ hzφ
  obtain ⟨Mt, Dt, _, hMt, hMtn, hDt, hDtn, _, _, hptt⟩ := HE γ hγE hR P hP ν m c1 hblock hk e he true φ hext hcφ hpφ hzφ
  let X := CE * eps * Real.sqrt γ
  have hX : 0 ≤ X := by rw [show X = CE * δ by dsimp only [X, δ]; ring]; exact mul_nonneg hCE.le hδ
  have hX' : X ≤ CE := by rw [show X = CE * δ by dsimp only [X, δ]; ring]; exact mul_le_of_le_one_right hCE.le hδ₁
  have hM2 := hM.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 12)
  have hM2n := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 12)).trans hMn
  have hMt2 := hMt.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 12)
  have hMt2n := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 12)).trans hMtn
  have hM8 := hM.mono_exponent (by norm_num : (8 : ℝ≥0∞) ≤ 12)
  have hM8n := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (8 : ℝ≥0∞) ≤ 12)).trans
    (hMn.trans (ENNReal.ofReal_le_ofReal hX'))
  have hD2 := hD.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hD2n := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)).trans hDn
  have hDt2 := hDt.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hDt2n := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)).trans hDtn
  have H := HL γ hR.1 hγL hβ P hP ν m k hk₀
  dsimp only at H
  rw [hnk] at H
  have hIb : n + 2 - 1 = n + 1 := by omega
  rw [hIb] at hpt hptt
  have h₁ := H false χ T χl Bφ K X X 0 hBφ hK.le hX hX le_rfl hχ hsum hcard hφ
    (gr false) (ga true) (hgr false) (hga true) M (fun _ => 0) D YA hM2 hM2n (MemLp.zero)
    (by simp) hD2 hD2n (fun l _ => ⟨hYA l, (hYAn l).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩)
  have h₁' := h₁ (by
    filter_upwards [hpt, hptt, ae_all_iff.2 (fun l : Fin d → ℤ => hYApt l)] with ω
      ⟨hDω, u, ua, ur, F, hu, hua, hur, huF, huaF, hurF, hFc, hFn, _⟩
      ⟨_, ut, uta, utr, Ft, hut, huta, hutr, hutF, hutaF, hutrF, hFtc, hFtn, _⟩ hYω
    refine ⟨hDω, fun l _ => hYω l, ur, uta, F, 0, hur, huta, hurF, hutaF, hFc,
      (continuous_const : Continuous (fun _ : Vec d => (0 : Vec d))).continuousOn, hFn, ?_⟩
    rw [omission_zero_load_holder, mul_zero]
    exact zero_le)
  have h₂ := H true χ T χl Bφ K X X CE hBφ hK.le hX hX hCE.le hχ hsum hcard hφ
    (gr true) (g false) (hgr true) (hg false) Mt M Dt YN hMt2 hMt2n hM8 hM8n hDt2 hDt2n
    (fun l _ => hYN l)
  have h₂' := h₂ (by
    filter_upwards [hpt, hptt] with ω
      ⟨_, u, ua, ur, F, hu, hua, hur, huF, huaF, hurF, hFc, hFn, _⟩
      ⟨hDω, ut, uta, utr, Ft, hut, huta, hutr, hutF, hutaF, hutrF, hFtc, hFtn, _⟩
    exact ⟨hDω, fun _ _ => le_rfl, utr, u, Ft, F, hutr, hu, hutrF, huF, hFtc, hFc, hFtn, hFn⟩)
  have hσ : 0 ≤ σ := (effectiveDiffusivity P hP m ν).2.le
  have hrw : CL * Bφ * σ * (K + CE) * (X + X) = σ * C * Bφ * eps * Real.sqrt γ := by
    dsimp only [X, C]
    ring
  refine ⟨h₁'.1, h₁'.2.trans ?_, h₂'.1, h₂'.2.trans_eq (by rw [hrw])⟩
  apply mul_le_mul' _ le_rfl
  rw [← hrw]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hCE.le) (by positivity)) (add_nonneg hX hX))

end SpontaneousStochasticity.Omit
