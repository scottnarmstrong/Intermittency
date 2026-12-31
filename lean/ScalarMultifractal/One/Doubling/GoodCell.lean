module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.One.Doubling.Count
public import ScalarMultifractal.One.Doubling.Limit
public import ScalarMultifractal.One.Blocks.Restrict
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.One.Doubling.Compare
import ScalarMultifractal.One.Doubling.DimPass
import ScalarMultifractal.One.Pair.Passage

/-! # The local dimensions on a doubling cell with a good copy (Section 14.1, Step 6e)

Source: `sections/14b-one.tex:185-209`. The upper bound of (e.one3.star) with an error of half the mass of
the cell: if the local dimensions of the energy measure of the window of the copy are in `S` on `A_*`, those
of `τ` are in `S` on the cell outside a set of at most half its mass. The constants are chosen in the order
`g`, `B`, `b`, `ε₂`, `t`, `γ₀`. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.Dimension.Local (upperShellSize)
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Doubling

open Blocks

/-- **A doubling cell with a good copy.** -/
theorem exists_localDims_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcs : 0 < cstar ∧ cstar ≤ 3 / 2) (g : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ b₀ : ℕ, ∃ (b : ℕ) (ε₂ : ℝ), b₀ ≤ b ∧ 0 < ε₂ ∧ ∀ t : ℝ, ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ {ν : ℕ → {v : ℝ // 0 < v}} {ω η : ℤ → ShellField d} {A A' : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hA' : ∀ E, MeasurableSet E → (A' E).PosSemidef),
    (∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0))) →
    (∀ E, MeasurableSet E → A' E = A' (E ∩ closure (cube (0 : Vec d) 0))) →
    ∀ {l : ℤ}, l ≤ -2 - b → ∀ {x z : Vec d},
    cube x (l + 2 + b) ⊆ cube z (l + 2 + b + g) → cube z (l + 2 + b + g) ⊆ cube 0 0 →
    (∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ y, χ y ∂•A))) →
    (∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity M.gamma (l + 2) (ν n))
        (freshEnv M.gamma x (l + 2) η) χ) atTop (𝓝 (∫ᵛ y, χ y ∂•A'))) →
    (∀ (v : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
      v.1 * ∫ y in cube x (l + 2), χ ((3 : ℝ) ^ (-(l + 2)) • (y - x)) * vecNormSq
          (solutionGrad (cube x (l + 2)) (cube_isDomain x (l + 2)) (coeffField v.1 (l + 2) η)
            (coeffField_isUniformlyElliptic v.2 (l + 2) η (cube_isDomain x (l + 2)).2.1) ζ 0 y) =
        sigmaBar { M with nu := v.1, nu_pos := v.2 } (l + 2) * (volume (cube x (l + 2))).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (l + 2) v)
            (freshEnv M.gamma x (l + 2) η) χ) ζ)) →
    traceMeasure A hA (frontier (cube x l)) = 0 →
    traceMeasure A hA (frontier (cube z (l + 2 + b + g))) = 0 →
    0 < (traceMeasure A hA).real (cube x l) →
    (traceMeasure A hA).real (cube z (l + 2 + b + g)) * (volume (cube x l)).toReal ≤
      2 ^ 32 * (volume (cube z (l + 2 + b + g))).toReal * (traceMeasure A hA).real (cube x l) →
    upperShellSize γ x l ω ≤ t →
    (∃ᶠ n in atTop, ErrorTest { M with nu := (ν n).1, nu_pos := (ν n).2 } ε₂ b l x ω ∧
      IsReplaced { M with nu := (ν n).1, nu_pos := (ν n).2 } B x (l + 2) ω η) →
    ∀ {S : Set (EReal × EReal)}, MeasurableSet S → traceMeasure A' hA' (dimSet Sᶜ A' hA') = 0 →
    (traceMeasure A hA).real (cube x l ∩ localDims (traceMeasure A hA) ⁻¹' Sᶜ) ≤
      1 / 2 * (traceMeasure A hA).real (cube x l) := by
  obtain ⟨C, hC, H⟩ := exists_doubling_energy_le d hd cstar hcs
  obtain ⟨B, hB, H⟩ := H (2 ^ 32) (1 / 2) g (by positivity) (by positivity)
  refine ⟨B, hB, fun b₀ ↦ ?_⟩
  obtain ⟨b, ε₂, hb, hε₂, H⟩ := H b₀
  refine ⟨b, ε₂, hb, hε₂, fun t ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H t
  refine ⟨γ₀, hγ₀.1, ?_⟩
  intro γ M hM hγ ν ω η A A' hA hA' hs hs' l hl x z hVU hU hconv hconv' hunits hfx hfz hpos hdens hZ hfreq
    S hS hdim
  have hI : cube x l ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset x (by lia)).trans (hVU.trans hU)
  have hev := Pair.eventually_trace_le M hA hs hconv hI hU hfx hfz hpos (by positivity) hdens
  set K : ℝ := C * 2 ^ 32 * 3 ^ (d * g) with hK
  have hK0 : 0 ≤ K := by positivity
  refine measureReal_localDims_le hS hdim (c := (traceMeasure A hA).real (cube x l) * K) fun E hE ↦ ?_
  refine (measureReal_doubling_le M hA hA' hs hs' hI hconv hconv' hunits hfx hK0 (δ := 1 / 2)
    ((hfreq.and_eventually hev).mono ?_) hE).trans_eq (by ring)
  rintro n ⟨⟨hT, hR⟩, -, hd'⟩ χ hχ hχ01 T hT0 hunit
  exact H γ { M with nu := (ν n).1, nu_pos := (ν n).2 } hM hγ l hl x z ω η hVU hU hT.1 hT.2 hZ hd' hR
    χ hχ hχ01 T hT0 hunit

end ScalarMultifractal.One.Doubling
