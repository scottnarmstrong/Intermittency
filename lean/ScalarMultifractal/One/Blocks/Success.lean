module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.energyTensor
public import ScalarMultifractal.One.Blocks.Compare
public import ScalarMultifractal.One.Blocks.Tests
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.One.Blocks.Pattern

/-! # The comparison in a successful block (Section 14.1, Step 2d)

Source: `sections/14b-one.tex:78-99`. The tests of a successful block are the hypotheses of the
comparison of the solution with the affine solutions of the windows. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

/-- **The comparison in a successful block**, displays `e.one0.slope`, `e.one0.lower` and
`e.one0.close`. For a block with `V ⊆ U ⊆ D` which is successful at `ν = M.nu` and has the density
condition `e.one0.dens`, one solution `u` with affine boundary values has, on the smaller cube of
every window, a gradient close to that of the affine solution of the window with one slope `ζ`. -/
theorem exists_successful_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcs : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cs cz γ₀ : ℝ, 1 ≤ Cs ∧ 0 < cz ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ (β A₀ : ℝ) (g s₀ b₀ : ℕ), 0 < β → 0 < A₀ →
      ∃ (η : ℝ) (b : ℕ) (ε₂ : ℝ), η ∈ Set.Ioc 0 (1 / 2) ∧ b₀ ≤ b ∧ ε₂ ∈ Set.Ioc 0 1 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (S : Set (EReal × EReal)) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (Z : Set (VectorMeasure (Vec d) (Mat d)))
        (J : ℕ), 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ →
      ∀ (r : ℤ), r ≤ -2 - b → ∀ (q ρ z : Vec d) (ω : ℤ → ShellField d),
      cube q (r + 2 + b) ⊆ cube z (r + 2 + b + g) → cube z (r + 2 + b + g) ⊆ cube 0 0 →
      IsSuccessful M S μ hμ Z β η ε₂ J s₀ b r q ρ ω →
      0 < Matrix.trace (energyTensor M 0 (cube q r) ω) →
      Matrix.trace (energyTensor M 0 (cube z (r + 2 + b + g)) ω) ≤
        2 * A₀ * Matrix.trace (energyTensor M 0 (cube q r) ω) →
      let θ := Real.sqrt (sigmaBar M 0 * Matrix.trace (energyTensor M 0 (cube q r) ω) /
        sigmaBar M (r + 2))
      ∃ (a : Fin d) (ζ : Vec d), vecNorm ζ ≤ Cs * Real.sqrt (2 * A₀ * 3 ^ (d * g)) * θ ∧
      cz * θ ≤ vecNorm ζ ∧
      ∀ i < J, (sigmaBar M (r - s₀) * (volume (cube (windowCentre s₀ r q ρ i) (r - s₀))).toReal)⁻¹ *
          ∫ p in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2), M.nu * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 p -
            solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField M.nu (r - s₀) ω)
              (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 p) ≤
        β / 16 * vecNorm ζ ^ 2 := by
  obtain ⟨Cs, cz, γ₀, hCs, hcz, hγ₀, H⟩ := exists_block_comparison_energy d hd cstar hcs
  refine ⟨Cs, cz, γ₀, hCs, hcz, hγ₀, fun β A₀ g s₀ b₀ hβ hA₀ ↦ ?_⟩
  obtain ⟨η, b, ε₂, hη, hb, hε, H⟩ := H β A₀ g s₀ b₀ hβ hA₀
  refine ⟨η, b, ε₂, hη, hb, hε, ?_⟩
  intro γ M hM hγ S μ hμ Z J hJ r hr q ρ z ω hVU hU hs hpos hdens
  obtain ⟨a, ζ, h1, h2, h3⟩ := H γ M hM hγ r hr q z ω hVU hU hs.2.2.1 hs.2.2.2 hpos hdens
  exact ⟨a, ζ, h1, h2, fun i hi ↦ h3 _ ((subset_closure.trans (closure_window_subset hJ r q ρ hi)).trans
    (TwoLevel.chainA_cube_subset _ (by lia))) (hs.1.1 i hi).2 (hs.2.1 i hi)⟩

end ScalarMultifractal.One.Blocks
