module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Diff.Core.SevenEvents
import ScalarMultifractal.One.Blocks.FreshTest

/-! # The core moment with Test 1 (Section 14.2, Step 6)

Source: `sections/14b-one.tex:492-531`, display `e.dif4.core`, for the core event with the failures of Test 1 of
Section 14.1. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Blocks
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Core

/-- **The core moment with Test 1.** -/
theorem exists_core_moment_freshTest (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (C₂ β : ℝ) (g₀ J : ℕ), 0 ≤ C₂ ∧ 0 < β ∧ 0 < J ∧ ∀ (b : ℕ) (v η : ℝ), 0 < v → 0 < η → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∀ g : ℕ, g₀ ≤ g → γ * (b + g + 3 : ℕ) * Real.log 3 ≤ 1 / 20 →
    ∀ lam : ℝ, 0 ≤ lam → ∃ M₀ : ℕ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ →
    ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
    (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
      ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
    ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
    IsWeakSeqCompact Z ∧ ∀ (ν : {u : ℝ // 0 < u}) (s₀ : ℕ), 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ →
    let Mν := ({ M with nu := ν.1, nu_pos := ν.2 } : ABKModel d)
    ∀ (G : BlockGrid), G.b = b → G.g = g → M₀ ≤ G.M → d₁ + 4 ∣ G.M → 10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 →
    ∀ T : ℕ, molecularRatio Mν.nu γ cstar (-G.r - (2 * d + 1) * T * (G.M * G.H : ℕ)) ≤ (blockLength κ γ : ℝ)⁻¹ →
    (∀ t, 1 ≤ t → t < T →
      sigmaBar Mν (G.top (t + 1)) ≤ 4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar Mν (G.top t)) →
    ∀ s, 1 ≤ s → s ≤ T → ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace Mν (ENNReal.ofReal (Real.exp lam - 1)) G d₁
          (coreFail Mν γ G v (blockEvent G (freshFail Mν S μ hμ Z β η J s₀))) s ω ∂completedLaw Mν ≤
      ENNReal.ofReal ((3 / 2) ^ (s - 1) * (Real.sqrt C₂ * Real.exp lam)) := by
  obtain ⟨C₂, g₀, hC₂, H₁⟩ := exists_coreFail_moment d hd hcstar hκ
  obtain ⟨β, hβ, H₂⟩ := exists_fresh_failures d hd cstar hcstar
  obtain ⟨J, hJ, H₂⟩ := H₂ (Real.exp (-16)) (Real.exp_pos _)
  refine ⟨C₂, β, g₀, J, hC₂, hβ, hJ, fun b v η hv hη ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ b v hv
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ η hη
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ g hg hgH lam hlam ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨M₀, H₁⟩ := H₁ d₁ hd₁ hd₁' γ hγ hle.1 c₂ hc₂ g hg hgH lam hlam
  refine ⟨M₀, fun M hM hrot μ hE hμ S hS half ↦ ?_⟩
  obtain ⟨Z, hZr, hZc, H₂⟩ := H₂ γ hγ hle.2 M hM hrot μ hE hμ S hS half
  refine ⟨Z, hZr, hZc, fun ν s₀ hs₀ G hGb hGg hMG hdvd hs hs' ↦ ?_⟩
  let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  exact H₁ Mν hM hrot G hGb hGg hMG hdvd hs hs' J s₀ hs₀ (freshFail Mν S μ hμ Z β η J s₀)
    (fun t j _ x ↦ @MeasurableSet.compl _ _ (_) ((H₂ ν s₀).1 _ _ _)) fun k r q ρ h n ↦ by
      convert (H₂ ν s₀).2 hs₀ k r q ρ h n
      rfl

end ScalarMultifractal.One.Diff.Core
