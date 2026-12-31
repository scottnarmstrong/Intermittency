module

public import IntermittentField.Inviscid.PreA.Parameters
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatD_affineError
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_E

/-! # `Flat.qiflatD_Z`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d] {γ cstar : ℝ}

/-- The four nonnegative terms of (e.flat.Z) at one positive viscosity. -/
@[expose] def qiflatD_Z (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 α varsigma : ℝ) (kC L : ℕ)
    (S : Set (Fin d → qiLittleHolder d)) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  let s := (Annealed.sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 : ℝ)
  let a := coeffField ν.1 0 ω
  ENNReal.ofReal (ivpre_R M ν ω) + qiflatS1_E S s (Annealed.sigmaBar _ _).2 a
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) +
    ENNReal.ofReal ((3 : ℝ) ^ ((1 - α) * (ivpre_X M hP ν C1 α kC ω : ℝ) / 2)) +
    ENNReal.ofReal ((3 : ℝ) ^ (varsigma * (L : ℝ))) * ∑ i, qiflatD_affineError ν L ω i

end QuenchedIntermittency.Flat
