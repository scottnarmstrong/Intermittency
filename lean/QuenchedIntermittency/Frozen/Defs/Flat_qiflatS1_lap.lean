module

public import AnomalousScaling.Frozen.const_isUniformlyElliptic
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_sol

/-! # `Flat.qiflatS1_lap`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- `v_g`: the `H^1_0(D)` solution of `-s Δ v = ∇·g`. -/
@[expose] def qiflatS1_lap (s : ℝ) (hs : 0 < s) (g : Fin d → qiLittleHolder d) : Vec d → ℝ :=
  qiflatS1_sol (fun _ ↦ s • (1 : Mat d)) (const_isUniformlyElliptic hs _) g

end QuenchedIntermittency.Flat
