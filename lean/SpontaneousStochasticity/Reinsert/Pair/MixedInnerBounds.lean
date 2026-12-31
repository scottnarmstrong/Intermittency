module

public import SpontaneousStochasticity.Reinsert.Pair.PairingTest
public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Reinsert.Pair.EvenPairNorm
import SpontaneousStochasticity.Reinsert.Pair.NeutralPairNorm
import SpontaneousStochasticity.Reinsert.Pair.OrientedPairingMoment
import SpontaneousStochasticity.Reinsert.Pair.OrientedPairGradients
import SpontaneousStochasticity.Cellprob.RegularLaw

/-! # The two mixed products in the pairing comparison -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Pairing PairingScaling Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal InnerProductSpace

/-- Each pairing of an even correction with a neutral potential contributes at most the scaled
second-order pairing error in sections/05-contraction.tex:352. -/
theorem exists_reinsertion_mixed_inner_bounds (d : ℕ) (cstar : ℝ)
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
    let D := (1 / 2 : ℝ) • ((F (some false) - F none) + (F (some true) - F none))
    let E := (1 / 2 : ℝ) • ((Ft (some false) - Ft none) + (Ft (some true) - Ft none))
    let V := Diffstat.stationaryFullGradient P e (F none)
    let W := Diffstat.stationaryFullGradient P e (Ft none)
    let b := ENNReal.ofReal (B * C * (γ * (h₀ : ℝ)) * σ) * localPairingFourthMoment hP Creg m ν
    ENNReal.ofReal |ν.1 * ⟪V, E⟫_ℝ| ≤ b ∧ ENNReal.ofReal |ν.1 * ⟪D, W⟫_ℝ| ≤ b := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Ce, g₁, hCe, hg₁, h32, HE⟩ :=
    exists_reinsertion_second_order_bound d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cn, g₂, hCn, hg₂, _, HN⟩ :=
    exists_reinsertion_neutral_pair_norm d cstar hd hcstar Creg hreg K1 cH henergy
  let C := 2 * Ce * Cn
  refine ⟨C, min g₁ g₂, by dsimp only [C]; positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e he F Ft hF hFt χ hc hχc hχs hχm B hB hχB D E V W b
  let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  let p := ENNReal.ofReal (8 / 3)
  let β := Creg * Real.sqrt γ
  have hβ₀ : 0 ≤ β := mul_nonneg (zero_le_one.trans hr.2.1) (Real.sqrt_nonneg _)
  have hβ : β < 1 / 2 := by dsimp only [β]; linarith only [hr.2.2.1, hg]
  have hh₀ : 0 ≤ h₀ := le_trans (by norm_num) hb.2.2.2.2.1
  have h₀h : h₀ ≤ h := by have H := hb.2.2.2.2.2; omega
  let x := γ * (h₀ : ℝ)
  have hx : 0 ≤ x := mul_nonneg hg.le (by exact_mod_cast hh₀)
  obtain ⟨δ, G, hδ, hG, hGn⟩ := HE γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb
    e 0 he F Ft hF hFt
  obtain ⟨u, hu, hNu, hNun⟩ := HN γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb e 0 he F hF false
  obtain ⟨v, hv, hNv, hNvn⟩ := HN γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb e 0 he F hF true
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
  let T (adj : Bool) : OmegaReg d γ → OmegaReg d γ := if adj then negateOmegaReg else id
  let a (ω : OmegaReg d γ) y := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) y
  let w (adj : Bool) (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ adj false ω + δ adj true ω)
  let Gu (ω : OmegaReg d γ) := reinsertionCenteredLoad Q
    (finiteShellIncrement ω.1 (m + h₀) (m + h)) (u ω).toFun
  let Gv (ω : OmegaReg d γ) := reinsertionCenteredLoad Q
    (finiteShellIncrement (negateOmegaReg ω).1 (m + h₀) (m + h)) (v ω).toFun
  have hf := reinsertion_pairing_gradient_carriers hP ν m h h₀ hh₀ h₀h e F Ft hF hFt false
  have ha := reinsertion_pairing_gradient_carriers hP ν m h h₀ hh₀ h₀h e F Ft hF hFt true
  have hU : ∀ᵐ ω ∂μ, ((u ω).grad =ᵐ[volumeMeasureOn Q] fun x => (shellRealization V ω.1 x).toVec) ∧
      ContinuousOn (u ω).toFun (closure Q) ∧ ContinuousOn (Gu ω) (closure Q) ∧
      IsDivFormWeakSolutionOn (a ω) Q (u ω) (Gu ω) := by
    filter_upwards [hu, hf.1] with ω hw hfω
    exact ⟨hw.1.trans (Filter.EventuallyEq.symm (hfω.filter_mono (ae_mono Measure.restrict_le_self))), hw.2⟩
  have hV : ∀ᵐ ω ∂μ, ((v ω).grad =ᵐ[volumeMeasureOn Q] fun x => (shellRealization W ω.1 x).toVec) ∧
      ContinuousOn (v ω).toFun (closure Q) ∧ ContinuousOn (Gv ω) (closure Q) ∧
      IsDivFormWeakSolutionOn (a (negateOmegaReg ω)) Q (v ω) (Gv ω) := by
    filter_upwards [hv, ha.1] with ω hw hfω
    exact ⟨hw.1.trans (Filter.EventuallyEq.symm (hfω.filter_mono (ae_mono Measure.restrict_le_self))), hw.2⟩
  have hE (adj : Bool) : ∀ᵐ ω ∂μ, ((w adj ω).grad =ᵐ[volumeMeasureOn Q] fun x =>
        (shellRealization (if adj then E else D) ω.1 x).toVec) ∧
      ContinuousOn (w adj ω).toFun (closure Q) ∧ ContinuousOn (G adj ω) (closure Q) ∧
      IsDivFormWeakSolutionOn (a (T adj ω)) Q (w adj ω) (G adj ω) := by
    have hg₀ := (reinsertion_pairing_gradient_carriers hP ν m h h₀ hh₀ h₀h e F Ft hF hFt adj).2.2
    filter_upwards [hδ, hg₀] with ω hw hgω
    have hwg := ((hw adj).1 false).add ((hw adj).1 true)
    have hG := Filter.EventuallyEq.symm (hgω.filter_mono (ae_mono
      (show volumeMeasureOn Q ≤ (volume : Measure (Vec d)) from Measure.restrict_le_self)))
    have hg' : (w adj ω).grad =ᵐ[volumeMeasureOn Q] fun x =>
        (shellRealization (if adj then E else D) ω.1 x).toVec := by
      change ((1 / 2 : ℝ) • (δ adj false ω + δ adj true ω)).grad =ᵐ[volumeMeasureOn Q] _
      rw [H1Function.smul_grad, H1Function.add_grad]
      refine (hwg.fun_comp ((1 / 2 : ℝ) • ·)).trans ?_
      cases adj <;> exact hG
    exact ⟨hg', (hw adj).2.1, (hw adj).2.2.2.1, (hw adj).2.2.2.2⟩
  let N (adj : Bool) (ω : OmegaReg d γ) := holderPairNorm m β σ Q (w adj ω).toFun (G adj ω)
  have hEfn : eLpNorm (N false) p μ ≤ ENNReal.ofReal (Ce * x) :=
    (le_add_of_nonneg_right zero_le).trans hGn
  have hEtn : eLpNorm (N true) p μ ≤ ENNReal.ofReal (Ce * x) :=
    (le_add_of_nonneg_left zero_le).trans hGn
  have H := reinsertion_oriented_pairing_bound hP hg Creg hβ₀ hβ ν m χ hc hχc hχs hχm B hB hχB
  have h₁ := H V E u (w true) Gu (G true) hU (hE true) hNu (hG true)
  have h₂ := H D W (w false) v (G false) Gv (hE false) hV (hG false) hNv
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hA : 0 ≤ 2 * B * σ := by positivity
  refine ⟨(reinsertion_pairing_product_bound hA hCn.le hNun hEtn h₁).trans_eq ?_,
    (reinsertion_pairing_product_bound hA (mul_nonneg hCe.le hx) hEfn hNvn h₂).trans_eq ?_⟩ <;>
    dsimp only [b, C] <;> congr 2 <;> ring

end SpontaneousStochasticity.Reinsert
