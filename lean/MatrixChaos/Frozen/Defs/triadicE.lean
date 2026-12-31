module

public import MatrixChaos.Frozen.Defs.mBeta

/-! # `triadicE`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:441-449`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- `E_N^disc(x) := m_β^{-(N+1)} e^{β X_N(x)} ⋯ e^{β X_1(x)} e^{β X_0(x)}` (e.sep.disc); the
source defines it when `m_β ≠ 0`. -/
noncomputable def triadicE (β : ℝ) (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  mBeta P X β ^ (-((N : ℤ) + 1)) •
    ((List.range (N + 1)).reverse.map fun k => NormedSpace.exp (β • X k ω x)).prod

end MatrixChaos
