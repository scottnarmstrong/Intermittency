module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Inviscid.Measure.Interior.Quad
public import IntermittentField.Inviscid.Scaling.Viscosity
public import ScalarMultifractal.One.Blocks.FreshEnv
public import ScalarMultifractal.One.Blocks.Pattern
public import ScalarMultifractal.One.Blocks.Units
import AnomalousScaling.SecondOrder.Slopes.Translate
import ScalarMultifractal.One.Pair.Limit

/-! # The event `Ω_0` of the zero-viscosity limit (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:101-102`. The windows of all lattice cells are countably many. One sequence
`ν_n ↓ 0` and one event of probability one serve the energy measure of `D̄` and those of all windows. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ}

/-- The environment of the unit cube is the environment itself. -/
theorem freshEnv_zero (γ : ℝ) (ω : ℤ → ShellField d) : freshEnv γ 0 0 ω = ω :=
  funext fun k ↦ ShellField.ext fun y ↦ by rw [freshEnv_apply]; simp

theorem viscosity_zero (γ : ℝ) (ν : {v : ℝ // 0 < v}) : ivscale_viscosity γ 0 ν = ν :=
  Subtype.ext (by simp [ivscale_viscosity])

/-- **The sequence `ν_n` and the event `Ω_0`.** On one event of probability one the energy measures of
`ω` and of the environments of all windows of all lattice cells converge weakly along `ν_n`, and the
energies of the affine solutions of the windows are the values of these measures. -/
theorem exists_seq_windowCentre {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ) (s₀ : ℕ) :
    haveI := neZero_of_model M
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto (fun n ↦ (ν n).1) atTop (𝓝[>] 0) ∧
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ χ : Vec d → ℝ, Continuous χ →
          Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•μ ω))) ∧
        ∀ (r : ℤ) (z z' : Fin d → ℤ) (i : ℕ),
          let x := windowCentre s₀ r (latticePt r z) (latticePt (r - 1) z') i
          (∀ χ : Vec d → ℝ, Continuous χ →
            Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity γ (r - s₀) (ν n))
              (freshEnv γ x (r - s₀) ω) χ) atTop (𝓝 (∫ᵛ y, χ y ∂•μ (freshEnv γ x (r - s₀) ω)))) ∧
          ∀ (v : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
            v.1 * ∫ y in cube x (r - s₀), χ ((3 : ℝ) ^ (-(r - s₀)) • (y - x)) * vecNormSq
              (solutionGrad (cube x (r - s₀)) (cube_isDomain x (r - s₀)) (coeffField v.1 (r - s₀) ω)
                (coeffField_isUniformlyElliptic v.2 (r - s₀) ω (cube_isDomain x (r - s₀)).2.1) ζ 0 y) =
            sigmaBar { M with nu := v.1, nu_pos := v.2 } (r - s₀) *
              (volume (cube x (r - s₀))).toReal *
              vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity γ (r - s₀) v)
                (freshEnv γ x (r - s₀) ω) χ) ζ) := by
  have := neZero_of_model M
  let ι := ℤ × (Fin d → ℤ) × (Fin d → ℤ) × ℕ
  let xc (p : ι) : Vec d := windowCentre s₀ p.1 (latticePt p.1 p.2.1) (latticePt (p.1 - 1) p.2.2.1) p.2.2.2
  let x (p : Option ι) : Vec d := p.elim 0 xc
  let w (p : Option ι) : ℤ := p.elim 0 fun p ↦ p.1 - s₀
  obtain ⟨ν, hν, h⟩ := exists_seq_tendsto_windows M hM hc hrot hμ x w
  refine ⟨ν, hν, ?_⟩
  have hu : ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ι, _ :=
    ae_all_iff.2 fun p ↦ ae_window_units M hM hc hrot (xc p) (p.1 - s₀)
  filter_upwards [h, hu] with ω h hu
  refine ⟨fun χ hχ ↦ ?_, fun r z z' i ↦ ⟨h (some (r, z, z', i)), hu (r, z, z', i)⟩⟩
  have := h none χ hχ
  simpa only [x, w, Option.elim_none, freshEnv_zero, viscosity_zero] using this

end ScalarMultifractal.One.Pair
