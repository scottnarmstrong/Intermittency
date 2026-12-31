module

import LagrangianIntermittency.Provider.coeffField_eq_anchoredStream_truncateShells
public import AnomalousScaling.Frozen.Defs.coeffField
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg

/-! # `coeffField_eq_anchoredStream_truncateShells`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The encoding of the cutoff field (07:9–11): on `Ω_♮`, AZ's `a_m = νI + k_m` is SS's anchored
stream of `ω^{(m)}` plus `νI` and a constant antisymmetric matrix (the shell values at the origin
of the scales `1, …, m`), so the two divergence-form operators coincide. -/
theorem coeffField_eq_anchoredStream_truncateShells {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : ℝ)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    ∃ K : Mat d, K.transpose = -K ∧ ∀ x : Vec d,
      (coeffField ν m ω).toFun x = ν • (1 : Mat d) +
        anchoredStream hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ x + K :=
  by exact LagrangianIntermittency.Provider.coeffField_eq_anchoredStream_truncateShells hγ ν m hω

end

end LagrangianIntermittency
