module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_lap

/-! # `Flat.qiflatS1_E`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- `Ẽ_ν` of (e.flat.E) for the viscosity with coefficient field `a` and diffusivity `s`:
`s ‖u_g - v_g‖_{L^∞(D)}` maximized over `g ∈ S`. -/
@[expose] def qiflatS1_E (S : Set (Fin d → qiLittleHolder d)) (s : ℝ) (hs : 0 < s)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) : ℝ≥0∞ :=
  ⨆ g ∈ S, ENNReal.ofReal s * eLpNorm (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤
    (volume.restrict (cube (0 : Vec d) 0))

end QuenchedIntermittency.Flat
