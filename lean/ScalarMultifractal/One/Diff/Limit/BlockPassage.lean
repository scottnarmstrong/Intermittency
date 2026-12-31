module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Diff.Core.GeomFail
public import ScalarMultifractal.One.Diff.Core.SevenEvents
public import ScalarMultifractal.One.Pair.Common
public import ScalarMultifractal.One.Pair.Light
public import ScalarMultifractal.One.Pair.Passage
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.One.Blocks.Success
import ScalarMultifractal.One.Pair.Constants
import ScalarMultifractal.One.Pair.Failure
import ScalarMultifractal.One.Pair.Windows

/-! # The blocks which miss the common set are not successful (Section 14.2, Steps 5 and 8)

Source: `sections/14b-one.tex:479-487` and `103-137`. Along one sequence of viscosities, an inner block where the
density does not drop and whose normalized measure is not in `F_S` is not successful at all small viscosities. The
blocks here are those of the grid with an arbitrary shift `r`. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.One.Blocks ScalarMultifractal.One.Pair ScalarMultifractal.One.Diff.Core
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Limit

/-- **The failures at zero viscosity**, with the constants `η, b, ε₂` of the comparison of energies. -/
theorem exists_eventually_not_blockSuccess (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (β : ℝ) (J g s₀ : ℕ), 0 < β → 0 < J → 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ →
    ∃ (η ε K : ℝ) (b : ℕ), 0 < η ∧ 0 < ε ∧ 1 ≤ K ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto (fun n ↦ (ν n).1) atTop (𝓝[>] 0) ∧ ∀ᵐ ω ∂M.P.toMeasure,
      (∀ χ : Vec d → ℝ, Continuous χ → Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•μ ω))) ∧
      (∀ (n : ℤ) (z : Fin d → ℤ), traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt n z) n)) = 0) ∧
      ∀ (S : Set (EReal × EReal)), MeasurableSet S → ∀ (Z : Set (VectorMeasure (Vec d) (Mat d))) (G : BlockGrid),
      G.b = b → G.g = g → ∀ x ∈ cube (0 : Vec d) (-2), ∀ j : ℕ, G.Inner j x →
      traceMeasure (μ ω) (hμ ω) (cube (latticePt (G.test j) (cellOf (G.test j) x)) (G.test j)) ≠ 0 →
      ¬ IsLight (2 ^ 32) (traceMeasure (μ ω) (hμ ω)) (G.outer j) (G.test j) x →
      cellLaw (traceMeasure (μ ω) (hμ ω)) (G.test j) (cellOf (G.test j) x) ∉ commonSet Z s₀ J K (J * β) →
      ∀ᶠ n in atTop, ¬ blockSuccess { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z β η ε J s₀ G j x ω := by
  obtain ⟨_, cz, γ₁, -, hcz, hγ₁, Hcmp⟩ := exists_successful_comparison d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, Hσ⟩ := exists_sigmaBar_window_le d hcstar.1
  obtain ⟨γ₃, hγ₃, Hface⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁.1 (lt_min hγ₂ hγ₃), fun β J g s₀ hβ hJ hs ↦ ?_⟩
  obtain ⟨η, b, ε, hη, -, hε, Hcmp⟩ := Hcmp β (2 ^ 32) g s₀ s₀ hβ (by positivity)
  refine ⟨η, ε, max 1 (2 * (2 * 3 ^ (s₀ + 2)) * (3 ^ s₀) ^ d / cz ^ 2), b, hη.1, hε.1, le_max_left _ _,
    fun γ hγ hle M hM hrot μ hμE hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hle2, hle3⟩ := hle
  obtain ⟨ν, hν0, hν⟩ := exists_seq_windowCentre M hM hcstar.1 hrot hμE s₀
  refine ⟨ν, hν0, ?_⟩
  obtain rfl := hM.1
  filter_upwards [hν, Hface _ hγ hle3 M hM hrot μ hμE] with ω h1 ⟨_, h2⟩
  have hface : ∀ (n : ℤ) (z : Fin d → ℤ), traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt n z) n)) = 0 :=
    (h2 none).2.1
  refine ⟨h1.1, hface, fun S hS Z G hb hg x hx j hin hpos hlight hF ↦ ?_⟩
  subst hb hg
  refine eventually_not_isSuccessful (g := G.g) (r := G.test j) (u := G.outer j) M hμ hμE.1 hS hJ hs h1.1 h1.2 hface hcz hβ
    (fun v r ↦ Hσ _ { M with nu := v.1, nu_pos := v.2 } hM hle2 s₀ r)
    (fun v r hr q ρ z hVU hU hsucc h0 hdens ↦ ?_) (le_max_right _ _) hx
    (by have := G.test_eq_outer j; lia)
    (by have : (0 : ℤ) ≤ j * G.H := by positivity
        rw [BlockGrid.outer]; lia) hin hpos hlight hF
  obtain ⟨a, ζ, -, h3⟩ := Hcmp _ { M with nu := v.1, nu_pos := v.2 } hM hle1 S μ hμ Z J hs r hr q ρ z ω
    hVU hU hsucc h0 hdens
  exact ⟨a, ζ, h3⟩

end ScalarMultifractal.One.Diff.Limit
