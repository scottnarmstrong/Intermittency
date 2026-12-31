module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import IntermittentField.Inviscid.Bridge.Cutoff
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.Prelim.Measurability.Cutoff

/-! Joint measurability in the viscosity and sample on the Sobolev carrier of §7.2, Step 1. -/

public section

open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling DivergenceFormProcess.Form Homogenization MeasureTheory

namespace IntermittentField

private abbrev SampleParams (d : ℕ) := {v : ℝ // 0 < v} × (ℤ → ShellField d)

private theorem ivbridge_measurable_cutoffEntry {d : ℕ} (m : ℤ) (i j : Fin d) :
    Measurable fun p : Vec d × (ℤ → ShellField d) ↦ coeffField 0 m p.2 p.1 i j :=
  LocalStability.measurable_coeffField_prod 0 m i j fun x ↦
    (measurable_apply_entry x i j).comp (measurable_coeffField 0 m)

private theorem ivbridge_coeffEntry_split {d : ℕ} (ν : ℝ) (m : ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (i j : Fin d) :
    coeffField ν m ω x i j = ν * (1 : Mat d) i j + coeffField 0 m ω x i j := by
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun A : Mat d ↦ A i j) (ivbridge_coeffField_split ν m ω x)

private theorem ivbridge_measurable_coeffEntry {d : ℕ} (m : ℤ) (i j : Fin d) :
    Measurable fun p : Vec d × SampleParams d ↦ coeffField p.2.1.1 m p.2.2 p.1 i j := by
  have hν : Measurable fun p : Vec d × SampleParams d ↦ p.2.1.1 :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hproj : Measurable fun p : Vec d × SampleParams d ↦ (p.1, p.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h₀ := (ivbridge_measurable_cutoffEntry m i j).comp hproj
  have h := (hν.mul_const ((1 : Mat d) i j)).add h₀
  exact (funext fun p : Vec d × SampleParams d ↦
    (ivbridge_coeffEntry_split p.2.1.1 m p.2.2 p.1 i j).symm) ▸ h

/-- The zero-trace correction to the affine Dirichlet solution is jointly measurable in
positive viscosity and the shells. The parameter space uses the Borel space of positive reals. -/
theorem ivbridge_measurable_solution {d : ℕ} [NeZero d] (m : ℤ) (ξ : Vec d) :
    StronglyMeasurable fun p : {v : ℝ // 0 < v} × (ℤ → ShellField d) ↦
      solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField p.1.1 m p.2)
        (coeffField_isUniformlyElliptic p.1.2 m p.2 (cube_isDomain 0 m).2.1) ξ 0 :=
  LocalStability.stronglyMeasurable_solutionZeroTrace_of_prod (cube_isDomain 0 m)
    (a := fun p : {v : ℝ // 0 < v} × (ℤ → ShellField d) ↦ coeffField p.1.1 m p.2)
    (ivbridge_measurable_coeffEntry m)
    (fun p ↦ coeffField_isUniformlyElliptic p.1.2 m p.2 (cube_isDomain 0 m).2.1)
    measurable_const 0

end IntermittentField
