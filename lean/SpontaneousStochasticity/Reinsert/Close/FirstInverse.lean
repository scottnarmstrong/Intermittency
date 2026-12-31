module

public import SpontaneousStochasticity.Reinsert.Close.JointFields
public import SpontaneousStochasticity.Reinsert.MollifiedInverse
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.BlockMollifiedMoments
import SpontaneousStochasticity.Reinsert.Close.BlockTrueFlux
import SpontaneousStochasticity.Reinsert.Close.FirstForcingIdentity
import SpontaneousStochasticity.Reinsert.Close.FirstForcingMoment
import SpontaneousStochasticity.Reinsert.Close.FirstForcingProducts
import SpontaneousStochasticity.Reinsert.Close.StationaryCutoffFlux
import SpontaneousStochasticity.Reinsert.RadialProbabilityKernel
import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceGeometry
import Algsuperdiff.Section3.Cutoff.ShellIndependence
import Mathlib.Analysis.Convolution

/-! # The order-ten stationary inverse for the signed corrections -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Interfaces.Compare Grad Radial
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise Convolution

private theorem reinsertion_comparison_block {γ cstar cH K1 Creg c1 : ℝ} {ν : {v : ℝ // 0 < v}}
    {m h₀ : ℤ} (hcH : 0 < cH) (hcH₁ : cH ≤ 1) (hg : 0 < γ) (hg₁ : γ ≤ 1 / 32)
    (hb : Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀) :
    IsComparisonBlock γ c1 h₀ := by
  obtain ⟨_, hc, hcb, hh, hh₀, hh₁⟩ := hb
  have hK : 1 ≤ contractionBlockK K1 Creg cH :=
    (one_le_inv₀ hcH).2 hcH₁ |>.trans ((le_max_right Creg cH⁻¹).trans (le_max_right K1 _))
  exact ⟨hg, hg₁, hc, hcb.trans ((inv_le_one₀ (zero_lt_one.trans_le hK)).2 hK), hh, hh₀, hh₁⟩

/-- At the origin, the mollified difference of either restored gradient
and the neutral gradient has order-ten norm at most a constant times
√(γh₀). This is the inverse step of sections/05-contraction.tex:334–337. -/
theorem exists_reinsertion_first_mollified_inverse (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1)
    (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ s : Bool,
    let W (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (-y) •
      (shellRealization (F (some s)) ω y - shellRealization (F none) ω y)
    MemLp W 10 P.toMeasure ∧
      eLpNorm W 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨CB, g₁, hCB, hg₁, h32, HB⟩ :=
    exists_reinsertion_block_mollified_moments d cstar hd hcstar ζ hζ hζc hζs Creg hreg K1 cH henergy
  obtain ⟨CD, g₂, hCD, hg₂, _, HD⟩ := exists_reinsertion_stationary_first_cutoff_flux
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨CA, g₃, hCA, hg₃, _, HA⟩ := exists_reinsertion_first_clipping_tail d cstar hd hcstar
  obtain ⟨g₄, hg₄, _, HF⟩ := exists_reinsertion_true_flux_integrable d cstar hd hcstar Creg hreg K1 cH henergy
  let γ₀ := min g₁ (min g₂ (min g₃ g₄))
  let Cinv := (4 / 3 : ℝ) * ‖EuclideanProjection.euclideanGradientProjection64 hd‖
  let Csum := 4 * CB + CD + CA * (CB + CB)
  let C := 1 + Cinv * Csum
  have hCi : 0 ≤ Cinv := by dsimp only [Cinv]; positivity
  have hCs : 0 ≤ Csum := by dsimp only [Csum]; positivity
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hCi hCs))
  refine ⟨C, γ₀, hC, lt_min hg₁ (lt_min hg₂ (lt_min hg₃ hg₄)), (min_le_left _ _).trans h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h e he F hF s W
  have hg₁' : γ ≤ g₁ := hγ.trans (min_le_left _ _)
  have hg₂' : γ ≤ g₂ := (hγ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hg₃' : γ ≤ g₃ := ((hγ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hg₄' : γ ≤ g₄ := ((hγ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hcomp := reinsertion_comparison_block henergy.1 henergy.2.1 hr.1 (hg₁'.trans h32) hb
  have hh₀ : 1 ≤ h₀ := hb.2.2.2.2.1
  have hh₀h : 4 * h₀ ≤ h := hb.2.2.2.2.2
  let σ : ℝ := effectiveDiffusivity P hP m ν
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  let B := Blocks.normalizedUpperBlock P hP ν m h h₀
  let Btr := clippedComparisonSkew hd ψ B
  let k := fun y => radialMollifier ζ m (-y)
  let η := volume.withDensity (fun y => ENNReal.ofReal (k y))
  have hz x (hx : (1 / 2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra hf
    exact (not_lt_of_ge hx) (hζs (subset_tsupport _ hf))
  obtain ⟨hη, hηconv⟩ := reinsertion_radial_probability_kernel ζ m hζ.continuous hζc hζn @hζr hz hζmass
  let : IsProbabilityMeasure η := hη
  let κ := reinsertionBlockSkew (d := d) m h h₀ (some s)
  let κ₀ := reinsertionBlockSkew (d := d) m h h₀ none
  let Φ := shellSkewFlux ν.1 κ (fun ω => HilbertVec.ofVec e + F (some s) ω)
  let Φ₀ := shellSkewFlux ν.1 κ₀ (fun ω => HilbertVec.ofVec e + F none ω)
  have hΦ : MemLp Φ 2 P.toMeasure :=
    HF γ hg₄' hr P hP ν m c1 h₀ hb e he (some s) (F (some s)) (hF (some s))
  have hΦ₀ : MemLp Φ₀ 2 P.toMeasure :=
    HF γ hg₄' hr P hP ν m c1 h₀ hb e he none (F none) (hF none)
  let V := F (some s) - F none
  let J := σ⁻¹ • (hΦ.toLp Φ - hΦ₀.toLp Φ₀)
  obtain ⟨hV, hJ⟩ := reinsertion_first_correction_carriers ν.1 σ e κ κ₀
    (F (some s)) (F none) (hF (some s)) (hF none) hΦ hΦ₀
  let Vavg (ω : ShellSequence d) := ∫ x, shellRealization V ω x ∂η
  let Javg (ω : ShellSequence d) := ∫ x, shellRealization J ω x ∂η
  let H (ω : ShellSequence d) := Javg ω - matToHilbertOperator d (1 + Btr ω 0) (Vavg ω)
  obtain ⟨hW, hH⟩ := reinsertion_first_forcing_identity hP hr.1 m h h₀ (by omega) (by omega)
    ν.1 σ hσ e s ζ hζ hζc hζn hζs (F (some s)) (F none) (fun ω => Btr ω 0) hη hΦ hΦ₀
  obtain ⟨⟨hVa, hVan⟩, ⟨hR₁, hR₁n⟩, ⟨hR₃, hR₃n⟩, ⟨hL, hLn⟩⟩ :=
    HB γ hg₁' hr P hP ν m c1 h₀ hb e he (some s) (F (some s)) (hF (some s))
  obtain ⟨⟨hV₀, hV₀n⟩, _, ⟨hR₃₀, hR₃₀n⟩, _⟩ :=
    HB γ hg₁' hr P hP ν m c1 h₀ hb e he none (F none) (hF none)
  obtain ⟨hR₂, hR₂n⟩ := HD γ hr.1 hg₂' hr P hP ν m c1 h₀ hb e 0 he F hF s
  simp only [zero_sub] at hR₂ hR₂n
  obtain ⟨hCL, hCLn⟩ := HA γ c1 hr.1 hg₃' P hP ν m h₀ hcomp ψ hψ
  let A (ω : ShellSequence d) := B ω 0 - Btr ω 0
  have hAm : Measurable A := by
    have h₁ : Measurable (fun ω => B ω 0) :=
      ((reinsertion_finite_field_joint (d := d) (m + h₀) (m + h)).comp
        (measurable_id.prodMk measurable_const)).const_smul σ⁻¹
    obtain ⟨φ, L, heq, _, hφ⟩ := SpontaneousStochasticity.Compare.comparison_bump_lipschitz hψ
    have h₂ : Measurable (fun ω => Btr ω 0) := by
      dsimp only [Btr, B]
      rw [SpontaneousStochasticity.Compare.clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h₀ hd heq]
      exact (SpontaneousStochasticity.Compare.clippedUpperBlock_measurable_upper
        hP ν m h h₀ hd hφ.continuous 0).mono
        (Algsuperdiff.Section3.Cutoff.shellIndexSigma_le_borel _) le_rfl
    exact h₁.sub h₂
  obtain ⟨hR₄, hR₄n⟩ := reinsertion_first_clipping_product hCB.le hCA.le A hAm hCL hCLn
    _ _ hVa hV₀ hVan hV₀n
  obtain ⟨hG, hGn⟩ := reinsertion_first_forcing_sum γ h₀ CB CD (CA * (CB + CB)) hr.1.le
    (by exact_mod_cast hh₀) hCB.le hCD.le (by positivity) s _ _ _ _ _ _
    hL hR₁ hR₂ hR₃ hR₃₀ hR₄ hLn hR₁n hR₂n hR₃n hR₃₀n hR₄n
  have hHe : H =ᵐ[P.toMeasure] _ := hH
  have hHp := hG.ae_eq hHe.symm
  have hHn : eLpNorm H 10 P.toMeasure ≤ ENNReal.ofReal (Csum * Real.sqrt (γ * (h₀ : ℝ))) :=
    (eLpNorm_congr_ae hHe).trans_le hGn
  have hH₁ : MemLp H (ENNReal.ofReal (10 : ℝ)) P.toMeasure := by simpa only [ENNReal.ofReal_ofNat] using hHp
  obtain ⟨hVp, hVn⟩ :=
    reinsertion_mollified_inverse P hP ν m h₀ hcomp ψ hψ false 10 (by norm_num) (by norm_num)
      η V J hV hJ hH₁
  rw [ENNReal.ofReal_ofNat] at hVp hVn
  have hVw := (reinsertion_correction_average_eq hP hr.1 m h h₀ (by omega) (by omega)
    ν.1 σ e s η (F (some s)) (F none) hΦ hΦ₀).1
  have hWe : Vavg =ᵐ[P.toMeasure] W := by
    filter_upwards [hVw] with ω hw
    rw [show Vavg ω = _ from hw, hηconv, convolution_lsmul_swap]
    simp only [W, zero_sub]
  refine ⟨hVp.ae_eq hWe, (eLpNorm_congr_ae hWe.symm).trans_le (hVn.trans ?_)⟩
  change ENNReal.ofReal Cinv * eLpNorm H 10 P.toMeasure ≤ _
  refine (mul_le_mul_right hHn _).trans ?_
  rw [← ENNReal.ofReal_mul hCi]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

end SpontaneousStochasticity.Reinsert
