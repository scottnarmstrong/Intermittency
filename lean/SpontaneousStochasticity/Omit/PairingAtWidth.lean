module

public import SpontaneousStochasticity.Interfaces.Omit
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Omit.SignedRemainders
import SpontaneousStochasticity.Omit.WeightedExpansion
import SpontaneousStochasticity.Omit.ExpansionPartition
import SpontaneousStochasticity.Omit.AffineReadout
import SpontaneousStochasticity.Omit.PairingSensitivity
import SpontaneousStochasticity.Omit.PairingConstants
import SpontaneousStochasticity.Compare.InterfaceBump

/-! # The stationary pairing comparison on an eligible block -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing Grad Blocks Diffstat
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Compare Interfaces.Energy Interfaces.Contract Compare
open scoped ENNReal InnerProductSpace

/-- The gap between the expansion widths leaves at least three cutoff
scales for the finite pairing partition. -/
theorem omission_pairing_width_depth {Chom eps γ : ℝ} (hC : 1 ≤ Chom) (hγ : 0 < γ) (hg₁ : γ ≤ 1) :
    4 ≤ omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉ := by
  have hc : (0 : ℤ) ≤ ⌈2 * Chom * |Real.log (eps ^ (2 : ℕ))|⌉ :=
    Int.ceil_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC)) (abs_nonneg _))
  have hd : (0 : ℤ) ≤ ⌈Real.log γ⁻¹ / Real.log 3⌉ := by
    apply Int.ceil_nonneg
    rw [Real.log_inv]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hγ.le hg₁)) (by positivity)
  unfold omissionFirstWidth
  have h := hc.trans (le_max_left _ (⌈4 * Real.log (eps ^ (-2 : ℤ)) / Real.log 3⌉ : ℤ))
  omega

/-- The stationary pairing bound holds for every admissible stationary
skew witness of the retained and clipped fields. Its constant is
chosen before the block width and the precision. -/
theorem exists_omission_pairing_at_width (d : ℕ) [NeZero d] (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (Creg K1 cH Chom : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c1 eps : ℝ, 0 < c1 → c1 ≤ 1 → eps ∈ Set.Ioc (0 : ℝ) (1 / 2) →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ),
          let h := blockWidth c1 γ
          let h₀ := omissionLowerWidth d Chom eps γ
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ {ρ : ℝ} (hk : IsStationarySkewField P
            (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ),
          ∀ {κt : ShellSequence d → Vec d → Mat d} {ρt : ℝ} (hkt : IsStationarySkewField P κt ρt),
          isOmissionComparisonSkew P hP ψ hd ν m h h₀ κt →
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
          (omissionBounds P hP Creg C eps ν m e hk hkt).2 := by
  obtain ⟨CR, hCR, HR⟩ :=
    exists_omission_signed_remainders d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom ψ hψ
  obtain ⟨Cχ, hCχ, Hχ⟩ := exists_omission_expansion_partition d
  obtain ⟨CG, gG, hCG, hgG, _, HG⟩ := exists_omission_comparison_at_width d cstar hd hcstar ψ hψ
  obtain ⟨gA, hgA, _, HA⟩ := exists_omission_affine_readout d cstar hcstar
  have HP := exists_omission_positive_comparison_derivative d cstar hd hcstar Creg K1 cH hreg hconstants ψ hψ
  let C := max 1 (max CG (4 * CR * Cχ))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro c1 eps hc1 hc1₁ heps
  obtain ⟨gP, hgP, _, HP⟩ := HP c1 hc1 hc1₁
  obtain ⟨gR, hgR, hgR32, HR⟩ := HR eps heps
  refine ⟨min gR (min gG (min gA gP)), lt_min hgR (lt_min hgG (lt_min hgA hgP)),
    (min_le_left _ _).trans hgR32, ?_⟩
  intro γ hγ hR P hP ν m h h₀ hblock ρ hk κt ρt hkt hκt e he
  have hγR := hγ.trans (min_le_left _ _)
  have hg₁ := hγ.trans (min_le_right _ _)
  have hγG := hg₁.trans (min_le_left _ _)
  have hg₂ := hg₁.trans (min_le_right _ _)
  have hγA := hg₂.trans (min_le_left _ _)
  have hγP := hg₂.trans (min_le_right _ _)
  have hγ32 := hγR.trans hgR32
  have hγ1 := hγ32.trans (by norm_num : (1 / 32 : ℝ) ≤ 1)
  have hcompare := (omission_moving_scales hChom.1 hR hγ32 ν m hblock).2.2.2
  have hh₀ : 0 ≤ h₀ := zero_le_one.trans hblock.2.2.2.2.1
  let k := omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉
  let n := m + k
  let b := n + 2
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have hk₄ : 4 ≤ k := omission_pairing_width_depth hChom.1 hR.1 hγ1
  have hn : n = m + omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉ := by dsimp only [n, k]; omega
  have hk' : n - m = k := by dsimp only [n]; omega
  let φ : ℝ → ℝ := fun t => ψ (max t 0)
  obtain ⟨hext, hφ⟩ := comparison_bump_extension hψ
  have hφc : Continuous φ := hφ.continuous
  have hφp (t : ℝ) (ht : 0 ≤ t) : φ t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show φ t = ψ t from hext ht]
    exact hψ.2.1 t ht
  have hφz (t : ℝ) (ht : 1 ≤ t) : φ t = 0 := (hext (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  let G := fun adjoint : Bool =>
    let s : ℝ := if adjoint then -1 else 1
    comparisonCorrector hP ν m h h₀ hd hφc hφp hφz s (by cases adjoint <;> simp [s]) e
  let Fᵢ := fun adjoint (i : Fin d) => stationaryCorrection hP
    (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint)
    ν (basisVec i)
  let p := fun adjoint ω => (HilbertVec.ofVec e + omissionBoxAverage hP b (G adjoint) ω).toVec
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let S := fun s => shellEffectiveConductivity (shellSkewCoeffLaw P s hkt)
  let Tbase (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
  let a := ⟪stationaryFullGradient P e (omissionBoxAverage hP b (G false)),
    stationaryFullGradient P e (omissionBoxAverage hP b (G true))⟫_ℝ
  obtain ⟨χ, T, χl, hχc, _, hχs, hχn, hχm, hχsum, hcard, hχl⟩ := Hχ m k (by omega)
  have hχm' : volumeAverage U χ = 1 / 2 := hχm
  have hχB (x : Vec d) : ‖χ x‖ ≤ Cχ := (hχn x).2
  have hχmeas := hχc.continuous.measurable
  have H₀ := HG γ c1 Chom eps hR.1 hγG heps P hP ν m hcompare e he false φ hext hφc hφp hφz
  have H₁ := HG γ c1 Chom eps hR.1 hγG heps P hP ν m hcompare e he true φ hext hφc hφp hφz
  obtain ⟨_, _, hlocG, V, hV, hVn, hVp⟩ := H₀
  obtain ⟨_, hHn, hlocH, _⟩ := H₁
  have hVpt : ∀ᵐ ω ∂P.toMeasure, Algsuperdiff.Section4.Support.normalizedL2On (openCube (0 : Vec d) ((3 : ℝ) ^ b))
      (fun x => ‖shellRealization (G false) ω x - omissionBoxAverage hP b (G false) ω‖) ≤ V ω := by
    simpa only [b, hn] using hVp
  have hGp := (comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hφc hφp hφz 1 (by simp) e).1
  have hHp := (comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hφc hφp hφz (-1) (by simp) e).1
  have ha := omission_pairing_slope_error hP b e (G false) (G true) hGp hHp
    (mul_nonneg (mul_nonneg hCG.le (sq_nonneg eps)) (pow_nonneg hR.1.le 3)) hV hVn hHn hVpt
  have hder := omission_comparison_derivative hP hd ψ φ hψ hext hφc hφp hφz ν m h₀ hcompare e he hkt hκt
  have ha' : |a - deriv S σ| ≤ CG * eps ^ 2 * γ ^ 3 := by
    rw [hder]
    exact ha
  have hD : 0 < deriv S σ := HP γ hγP hR P hP ν m h₀ hblock e he hkt hκt
  have Hrem := HR γ hγR hR P hP ν m c1 hblock hk e he φ hext hφc hφp hφz
  dsimp only at Hrem
  rw [← hn, hk'] at Hrem
  obtain ⟨h₁, hr₁, h₂, hr₂⟩ := Hrem χ T χl Cχ hCχ.le hχs hχsum hcard hχl
  have Haff := HA γ hR.1 hγA P hP m h h₀ n b ν hh₀ e (G false) (G true) hlocG hlocH χ hχmeas ⟨_, hχB⟩
  have Hsum := omission_weighted_expansion hP ν n hk e χ hχmeas hχB hχm'
    (p false) (p true) (Fᵢ false) (Fᵢ true) Haff.1 h₁ h₂
  rw [Haff.2, hχm'] at Hsum
  let g := fun adjoint => blockGradientRealization e
    (stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e)
  let ga := fun adjoint => omissionAffineGradient (p adjoint) (Fᵢ adjoint)
  let f₁ := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (g false ω x - ga false ω x) (ga true ω x))
  let f₂ := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (g true ω x - ga true ω x) (g false ω x))
  change omittedStationaryPairing hP hk ν e = 2 * ((1 / 2) * (ν.1 * deriv Tbase ν) * a) +
    2 * (∫ ω, f₁ ω ∂P.toMeasure) + 2 * (∫ ω, f₂ ω ∂P.toMeasure) at Hsum
  have hx : omittedStationaryPairing hP hk ν e = a * (ν.1 * deriv Tbase ν) +
      2 * (∫ ω, f₁ ω ∂P.toMeasure) + 2 * (∫ ω, f₂ ω ∂P.toMeasure) :=
    Hsum.trans (by ring)
  have hσ : 0 ≤ σ := (effectiveDiffusivity P hP m ν).2.le
  have hθ : 0 ≤ cutoffSensitivity P hP m ν := div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) hσ
  exact omission_pairing_constants hσ hθ hD.le hR.1.le heps.1.le hCR.le hCχ.le
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hx ha' (omission_cutoff_sensitivity_readout hP m ν) hr₁ hr₂

end SpontaneousStochasticity.Omit
