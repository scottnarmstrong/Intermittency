module

public import SpontaneousStochasticity.Omit.ComparisonAtWidth
public import SpontaneousStochasticity.Omit.SignedCloseness
public import SpontaneousStochasticity.Omit.SignedBaseMoment
import SpontaneousStochasticity.Omit.MovingTileAssembly
import SpontaneousStochasticity.Omit.MovingOscillation
import SpontaneousStochasticity.Omit.MovingDifference
import SpontaneousStochasticity.Omit.BoxSlopeMoments
import SpontaneousStochasticity.Omit.LoadScale
import SpontaneousStochasticity.Omit.DerivativeGap
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The oscillation of the signed expansion difference at the omission widths -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Compare Interfaces.Energy Compare
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Under the active block hypotheses the two windows occur in order
below the first retained shell and the block is admissible for comparison. -/
theorem omission_moving_scales {d : ℕ} {gamma cstar Creg K1 cH Chom eps c1 : ℝ}
    (hChom : 1 ≤ Chom) (hreg : IsContractionRegime gamma Creg) (hgamma : gamma ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ)
    (hblock : IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1
      (omissionLowerWidth d Chom eps gamma)) :
    let a := m + omissionFirstWidth Chom eps
    let n₂ := a + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    m ≤ a ∧ a ≤ n₂ ∧ n₂ + 2 ≤ m + h₀ ∧ IsComparisonBlock gamma c1 h₀ := by
  intro a n₂ h₀
  have hK : 1 ≤ contractionBlockK K1 Creg cH := hreg.2.1.trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hc1 : c1 ≤ 1 := hblock.2.2.1.trans (inv_le_one_of_one_le₀ hK)
  have hquarter : (h₀ : ℝ) ≤ (blockWidth c1 gamma : ℝ) / 4 := by
    have H : 4 * (h₀ : ℝ) ≤ (blockWidth c1 gamma : ℝ) := by exact_mod_cast hblock.2.2.2.2.2
    linarith only [H]
  obtain ⟨_, _, _, hb, hm, ha⟩ :=
    omission_scale_admissibility d hChom hreg.1 (hgamma.trans (by norm_num)) hc1 m hquarter
  exact ⟨hm, ha, hb, hreg.1, hgamma, hblock.2.1, hc1, hblock.2.2.2.1,
    hblock.2.2.2.2.1, hblock.2.2.2.2.2⟩

private theorem omission_small_gamma_factors {γ eps : ℝ} (hγ : 0 < γ) (hε : 0 < eps)
    (hγe : γ ≤ eps ^ 2) (he₁ : eps ≤ 1) :
    γ ≤ eps * Real.sqrt γ ∧ eps ^ 2 * γ ^ 3 ≤ eps * Real.sqrt γ := by
  have hx := Real.sqrt_le_sqrt hγe
  rw [Real.sqrt_sq hε.le] at hx
  have hg₁ : γ ≤ 1 := hγe.trans (pow_le_one₀ hε.le he₁)
  have hd : γ ≤ Real.sqrt γ := by
    have hs := Real.sqrt_le_sqrt hg₁
    rw [Real.sqrt_one] at hs
    nlinarith only [Real.sq_sqrt hγ.le, mul_nonneg (Real.sqrt_nonneg γ) (sub_nonneg.mpr hs)]
  have hg₃ : γ ^ 3 ≤ γ := by
    rw [show γ ^ 3 = γ * γ ^ 2 by ring]
    exact mul_le_of_le_one_right hγ.le (pow_le_one₀ hγ.le hg₁)
  exact ⟨by simpa only [← sq, Real.sq_sqrt hγ.le] using
    mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg γ),
    (mul_le_mul_of_nonneg_left (hg₃.trans hd) (sq_nonneg eps)).trans
      (mul_le_mul_of_nonneg_right (pow_two eps ▸ mul_le_of_le_one_right hε.le he₁) (Real.sqrt_nonneg γ))⟩

/-- The order-six oscillation estimate applies to every compatible
signed potential on the padded window, with the exact comparison slope. -/
theorem exists_omission_moving_at_width (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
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
          let a := m + omissionFirstWidth Chom eps
          let b := a + ⌈Real.log γ⁻¹ / Real.log 3⌉ + 2
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ {ρ : ℝ} (hk : IsStationarySkewField P
            (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ),
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool,
          ∀ (φ : ℝ → ℝ) (_hext : ∀ t ≥ 0, φ t = ψ t) (hc : Continuous φ)
            (hp : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ t ≥ 1, φ t = 0),
          let s : ℝ := if adjoint then -1 else 1
          let F := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
          let Fᵢ := fun i : Fin d => stationaryCorrection hP
            (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint)
            ν (basisVec i)
          let G := comparisonCorrector hP ν m h h₀ hd hc hp hz s (by cases adjoint <;> simp [s]) e
          let p := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b G ω).toVec
          let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
          let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
          ∃ M : ShellSequence d → ℝ, MemLp M 6 P.toMeasure ∧
            eLpNorm M 6 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) ∧
            ∀ᵐ ω ∂P.toMeasure, ∀ (u : H1Function U) (ui : Fin d → H1Function U),
              isBlockPotentialOn e F ω u → (∀ i, isBlockPotentialOn (basisVec i) (Fᵢ i) ω (ui i)) →
              let ξ := u - ∑ i, p ω i • ui i
              (3 : ℝ) ^ (-b) * normalizedL2On W (fun x => ξ.toFun x - volumeAverage W ξ.toFun) ≤ M ω := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_omission_signed_closeness d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom
  obtain ⟨C₂, hC₂, H₂⟩ := exists_omission_signed_base_moment d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom
  obtain ⟨C₁, g₁, hC₁, hg₁, _, H₁⟩ := exists_omission_comparison_at_width d cstar hd hcstar ψ hψ
  let A : ℝ := 4 / 3
  have hA : 0 ≤ A := by norm_num [A]
  obtain ⟨gV, CV, hgV, _, hCV, HV⟩ :=
    exists_omission_moving_tile_assembly d cstar hd hcstar Creg K1 cH A hA hreg hconstants
  obtain ⟨c, hc, HM⟩ := exists_omission_moving_oscillation d
  let CG := C₀ + C₁ + (d : ℝ) * (A * C₂)
  have hCG : 0 ≤ CG := by dsimp only [CG]; positivity
  let C := CV + c * CG
  refine ⟨C, add_pos_of_pos_of_nonneg hCV (mul_nonneg hc.le hCG), ?_⟩
  intro eps heps
  obtain ⟨g₀, hg₀, hg₀32, H₀⟩ := H₀ eps heps
  obtain ⟨g₂, hg₂, _, H₂⟩ := H₂ eps heps
  refine ⟨min g₀ (min g₁ (min g₂ (min gV (eps ^ 2)))), ?_, (min_le_left _ _).trans hg₀32, ?_⟩
  · exact lt_min hg₀ (lt_min hg₁ (lt_min hg₂ (lt_min hgV (sq_pos_of_pos heps.1))))
  intro γ hγ hR P hP ν m c1 h h₀ a b hblock ρ hk e he adjoint φ hext hcφ hpφ hzφ s F Fᵢ G p U W
  have hg : 0 < γ := hR.1
  have hg32 := hγ.trans ((min_le_left _ _).trans hg₀32)
  have hg' := hγ.trans (min_le_right _ _)
  have hg₁' := hg'.trans (min_le_left _ _)
  have hg'' := hg'.trans (min_le_right _ _)
  have hg₂' := hg''.trans (min_le_left _ _)
  have hg''' := hg''.trans (min_le_right _ _)
  have hgV' := hg'''.trans (min_le_left _ _)
  have hge := hg'''.trans (min_le_right _ _)
  obtain ⟨hm, ha, hb, hcompare⟩ := omission_moving_scales hChom.1 hR hg32 ν m hblock
  have hab : a < b := by dsimp only [b]; exact lt_of_le_of_lt ha (by omega)
  have hba : b ≤ m + h₀ := hb
  have heps₁ : eps ≤ 1 := heps.2.trans (by norm_num)
  obtain ⟨hγδ, hεδ⟩ := omission_small_gamma_factors hg heps.1 hge heps₁
  have hratio : (3 : ℝ) ^ (a - b) ≤ eps * Real.sqrt γ :=
    (zpow_le_zpow_right₀ (by norm_num) (show a - b ≤ a - (b - 2) by omega)).trans
      ((by simpa only [b, add_sub_cancel_right] using omission_moving_box_ratio Chom eps hg m :
        (3 : ℝ) ^ (a - (b - 2)) ≤ γ).trans hγδ)
  have hone (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) : φ t = 1 :=
    (hext t ht.1).trans (hψ.2.2.1 t ht)
  have Hnear := H₀ γ (hγ.trans (min_le_left _ _)) hR P hP ν m c1 hblock hk e he φ hcφ hpφ hzφ hone adjoint
  have Hbase (i : Fin d) := H₂ γ hg₂' hR P hP ν m c1 hblock (basisVec i) (vecNormSq_basisVec i) adjoint
  obtain ⟨h64, hGn, _, V₁, hV₁, hV₁n, hV₁p⟩ :=
    H₁ γ c1 Chom eps hg hg₁' heps P hP ν m hcompare e he adjoint φ hext hcφ hpφ hzφ
  have hp (i : Fin d) : MemLp (fun ω => p ω i) 24 P.toMeasure ∧
      eLpNorm (fun ω => p ω i) 24 P.toMeasure ≤ ENNReal.ofReal A := by
    have H := omission_box_slope_coordinate_moment hP b e G i (p := 64) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using h64)
    rw [ENNReal.ofReal_ofNat] at H
    exact ⟨H.1.mono_exponent (by norm_num),
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (24 : ℝ≥0∞) ≤ 64)).trans
        (H.2.trans ((add_le_add (show ENNReal.ofReal ‖HilbertVec.ofVec e‖ ≤ ENNReal.ofReal 1 by rw [he]) hGn).trans_eq
          (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; dsimp [A]; norm_num)))⟩
  let δ := eps * Real.sqrt γ
  have hδ : 0 ≤ δ := mul_nonneg heps.1.le (Real.sqrt_nonneg γ)
  have hV₁n' : eLpNorm V₁ 6 P.toMeasure ≤ ENNReal.ofReal (C₁ * δ) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (6 : ℝ≥0∞) ≤ 32)).trans
      (hV₁n.trans (ENNReal.ofReal_le_ofReal (by
        calc C₁ * eps ^ 2 * γ ^ 3 = C₁ * (eps ^ 2 * γ ^ 3) := by ring
             _ ≤ C₁ * δ := mul_le_mul_of_nonneg_left hεδ hC₁.le)))
  have H2 (i : Fin d) : MemLp (⇑(omissionBoxAverage hP a (Fᵢ i))) 8 P.toMeasure ∧
      eLpNorm (⇑(omissionBoxAverage hP a (Fᵢ i))) 8 P.toMeasure ≤ ENNReal.ofReal (C₂ * δ) := by
    simpa only [δ, mul_assoc] using Hbase i
  obtain ⟨D, hD, hDn, hDp⟩ := omission_moving_gradient_moment hP a b e F G Fᵢ hA
    (mul_nonneg hC₂.le hδ) (mul_nonneg hC₀.le hδ) (mul_nonneg hC₁.le hδ)
    (by simpa only [δ, mul_assoc] using Hnear) H2 hp V₁ (hV₁.mono_exponent (by norm_num)) hV₁n' hV₁p
  obtain ⟨V, hV, hVn, hVp⟩ := HV γ hgV' hR P hP ν m c1 h₀ a b hab (by omega) (by omega)
    hblock hk e he adjoint p hp
  have hVn' := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (6 : ℝ≥0∞) ≤ 8)).trans
    (hVn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hratio hCV.le)))
  have hDn' : eLpNorm D 6 P.toMeasure ≤ ENNReal.ofReal (CG * δ) :=
    hDn.trans_eq (by congr 1; dsimp only [CG]; ring)
  obtain ⟨M, hM, hMn, hMp⟩ := HM b (hV.mono_exponent (by norm_num)) hD (mul_nonneg hCV.le hδ)
    (mul_nonneg hCG hδ) hVn' hDn'
  refine ⟨M, hM, hMn.trans_eq (by congr 1; dsimp only [C, δ]; ring), ?_⟩
  filter_upwards [hDp, hVp, ae_omission_moving_difference hP a b hab.le e F Fᵢ] with ω hDω hVω hmove
  intro u ui hu hui ξ
  obtain ⟨v, hv, hvg⟩ := hmove u ui (p ω) hu hui
  have hWo := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ b)).isOpen
  have hWU : W ⊆ U := Dirmean.dirichlet_openCube_mono 0 (show b ≤ b + 1 by omega)
  exact hMp ω (ξ.restrict hWo hWU) v (hVω u ui hu hui v hv) (hDω v hvg)

end SpontaneousStochasticity.Omit
