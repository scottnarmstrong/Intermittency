module

public import SpontaneousStochasticity.Reinsert.Pair.PairingTest
public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
import SpontaneousStochasticity.Reinsert.Pair.SignedPairNorm
import SpontaneousStochasticity.Reinsert.Pair.OrientedPairingMoment
import SpontaneousStochasticity.Reinsert.Pair.OrientedPairGradients
import SpontaneousStochasticity.Cellprob.RegularLaw

/-! # The two signed products in the pairing comparison -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Pairing PairingScaling Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal InnerProductSpace

/-- Each product of signed corrections contributes at most the scaled
second-order pairing error in sections/05-contraction.tex:352. -/
theorem exists_reinsertion_signed_inner_bounds (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    ∀ (χ : Vec d → ℝ), ContDiff ℝ 1 χ → HasCompactSupport χ →
      tsupport χ ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ m) →
      volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ m)) χ = 1 / 2 →
    ∀ B : ℝ, 0 ≤ B → pairingTestSize m χ ≤ ENNReal.ofReal B →
    ∀ s : Bool, ENNReal.ofReal |ν.1 * ⟪F (some s) - F none, Ft (some s) - Ft none⟫_ℝ| ≤
      ENNReal.ofReal (B * C * (γ * (h₀ : ℝ)) * σ) * localPairingFourthMoment hP Creg m ν := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Cs, γ₀, hCs, hg₀, h32, HS⟩ :=
    exists_reinsertion_signed_pair_norm d cstar hd hcstar Creg hreg K1 cH henergy
  let C := 2 * Cs ^ 2
  refine ⟨C, γ₀, by dsimp only [C]; positivity, hg₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e he F Ft hF hFt χ hc hχc hχs hχm B hB hχB s
  let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
  let p := ENNReal.ofReal (8 / 3)
  let β := Creg * Real.sqrt γ
  have hp : p ≤ 6 := by norm_num [p]
  have hβ₀ : 0 ≤ β := mul_nonneg (zero_le_one.trans hr.2.1) (Real.sqrt_nonneg _)
  have hβ : β < 1 / 2 := by dsimp only [β]; linarith only [hr.2.2.1, hg]
  have hh₀ : 0 ≤ h₀ := le_trans (by norm_num) hb.2.2.2.2.1
  have h₀h : h₀ ≤ h := by have H := hb.2.2.2.2.2; omega
  let x := γ * (h₀ : ℝ)
  have hx : 0 ≤ x := mul_nonneg hg.le (by exact_mod_cast hh₀)
  obtain ⟨u, Gu, hu, hNu, hNun⟩ := HS γ hg hγ hr P hP ν m c1 h₀ hb e 0 he F hF false s
  obtain ⟨v, Gv, hv, hNv, hNvn⟩ := HS γ hg hγ hr P hP ν m c1 h₀ hb e 0 he F hF true s
  have hFsp := (reinsertion_pairing_gradient_carriers hP ν m h h₀ hh₀ h₀h e F Ft hF hFt false).2.1
  have hAsp := (reinsertion_pairing_gradient_carriers hP ν m h h₀ hh₀ h₀h e F Ft hF hFt true).2.1
  let X := F (some s) - F none
  let Y := Ft (some s) - Ft none
  have H := reinsertion_oriented_pairing_bound hP hg Creg hβ₀ hβ ν m χ hc hχc hχs hχm
    B hB hχB X Y u v Gu Gv
    (by filter_upwards [hu, hFsp] with ω hw hsp
        exact ⟨hw.1.trans (Filter.EventuallyEq.symm ((hsp s).filter_mono (ae_mono Measure.restrict_le_self))), hw.2⟩)
    (by filter_upwards [hv, hAsp] with ω hw hsp
        exact ⟨hw.1.trans (Filter.EventuallyEq.symm ((hsp s).filter_mono (ae_mono Measure.restrict_le_self))), hw.2⟩)
    (hNu.mono_exponent hp) (hNv.mono_exponent hp)
  have hσ := (effectiveDiffusivity P hP m ν).2
  refine (reinsertion_pairing_product_bound (mul_nonneg (by positivity) hσ.le)
    (mul_nonneg hCs.le (Real.sqrt_nonneg _))
    ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans hNun)
    ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans hNvn) H).trans_eq ?_
  congr 2
  dsimp only [C]
  rw [show 2 * B * σ * (Cs * Real.sqrt x) * (Cs * Real.sqrt x) =
    B * (2 * Cs ^ 2) * (Real.sqrt x) ^ 2 * σ by ring, Real.sq_sqrt hx]

end SpontaneousStochasticity.Reinsert
