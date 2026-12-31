module

import ScalarMultifractal.Provider.twoPoint_energy
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure

/-! # `twoPoint_energy`

Source: *The multifractal structure*, `sections/02-results.tex:24-29`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Proposition 3.2 (the two-point energy, `02-results.tex:24–29`). `γ_q`, `c_♭` (so
`p_♭ = c_♭ (γh)^{−1/2}`) are existential constants of the data (*Quenched intermittency*, Theorem
3.3); the hypothesis `p_♭ ≥ 4` is kept. `μ₂` is the exponent `μ_2` (value and uniqueness), and
almost surely on `{μ_tr(A_*) > 0}` the Riesz energy `∬ |x − y|^{−α} dμ_tr dμ_tr` is infinite for
every `α > δ = d − μ_2` (Euclidean distance). -/
theorem twoPoint_energy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pflat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μ₂ : ℝ, (IsDissipationExponent M 2 μ₂ ∧ ∀ x : ℝ, IsDissipationExponent M 2 x → x = μ₂) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
        ∀ α : ℝ, (d : ℝ) - μ₂ < α →
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α)
            ∂centralTraceMeasure (μ ω) hA ∂centralTraceMeasure (μ ω) hA = ⊤ :=
  by exact ScalarMultifractal.Provider.twoPoint_energy d hd cstar hcstar κ hκ

end

end ScalarMultifractal
