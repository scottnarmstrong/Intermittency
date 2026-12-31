module

public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Reinsert.Pair.EvenInverseInput
import SpontaneousStochasticity.Reinsert.MollifiedInverse

/-! # The order-four stationary inverse for the even correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Interfaces.Compare Grad Radial
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

/-- After summing the five even forcing terms, the stationary inverse
bounds the mollified even gradient by γh₀ in (L^4), as in
sections/05-contraction.tex:346. -/
theorem exists_reinsertion_even_mollified_inverse (d : ℕ) (cstar : ℝ)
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
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    let W (s : Bool) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (-y) •
      (shellRealization (F (some s)) ω y - shellRealization (F none) ω y)
    let We := (1 / 2 : ℝ) • (W false + W true)
    MemLp We 4 P.toMeasure ∧
      eLpNorm We 4 P.toMeasure ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C₀, γ₀, hC₀, hg₀, h32, H⟩ := exists_reinsertion_even_inverse_input d cstar hd hcstar ζ
    hζ hζc hζn hζr hζs hζmass ψ hψ Creg hreg K1 cH henergy
  let Cinv := (4 / 3 : ℝ) * ‖EuclideanProjection.euclideanGradientProjection64 hd‖
  let C := 1 + Cinv * C₀
  refine ⟨C, γ₀, by dsimp only [C, Cinv]; positivity, hg₀, h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h e he F Ft hF hFt W We
  have hcomp := reinsertion_even_comparison_block henergy.1 henergy.2.1 hr.1 (hγ.trans h32) hb
  obtain ⟨hη, hΦ, hV, hJ, hW, hHp, hHn⟩ := H γ hγ hr P hP ν m c1 h₀ hb e he F Ft hF hFt
  let η := volume.withDensity (fun y => ENNReal.ofReal (radialMollifier ζ m (-y)))
  let : IsProbabilityMeasure η := hη
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let Φ (s : Option Bool) := shellSkewFlux ν.1 (reinsertionBlockSkew m h h₀ s)
    (fun ω => HilbertVec.ofVec e + F s ω)
  let V (s : Bool) := F (some s) - F none
  let J (s : Bool) := σ⁻¹ • ((hΦ (some s)).toLp (Φ (some s)) - (hΦ none).toLp (Φ none))
  let Ve := (1 / 2 : ℝ) • (V false + V true)
  let Je := (1 / 2 : ℝ) • (J false + J true)
  let B := clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h₀)
  let H₀ (ω : ShellSequence d) := (∫ y, shellRealization Je ω y ∂η) -
    matToHilbertOperator d (1 + B ω 0) (∫ y, shellRealization Ve ω y ∂η)
  have hHp' : MemLp H₀ (ENNReal.ofReal (4 : ℝ)) P.toMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using hHp
  obtain ⟨hVp, hVn⟩ := reinsertion_mollified_inverse P hP ν m h₀ hcomp ψ hψ false 4
    (by norm_num) (by norm_num) η Ve Je hV hJ hHp'
  rw [ENNReal.ofReal_ofNat] at hVp hVn
  refine ⟨hVp.ae_eq hW, ?_⟩
  rw [← eLpNorm_congr_ae hW]
  refine hVn.trans ((mul_le_mul_right hHn (ENNReal.ofReal Cinv)).trans ?_)
  rw [← ENNReal.ofReal_mul (by dsimp only [Cinv]; positivity), ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have hx : 0 ≤ γ * (h₀ : ℝ) := mul_nonneg hr.1.le
    (by exact_mod_cast (show 0 ≤ h₀ by have := hb.2.2.2.2.1; omega))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx

end SpontaneousStochasticity.Reinsert
