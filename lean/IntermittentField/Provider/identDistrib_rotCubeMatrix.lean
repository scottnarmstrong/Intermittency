module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.neZero_of_model
public import Mathlib.Probability.IdentDistrib
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.rotCubeMatrix
import Mathlib.Analysis.Matrix.MeasurableSpace
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Cells.Rotation.Pullback

/-! Proof of `IntermittentField.identDistrib_rotCubeMatrix`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

theorem identDistrib_rotCubeMatrix (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (R : Mat d)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    haveI := neZero_of_model M
    IdentDistrib
      (fun ω (c : CubePair d) ↦ R.transpose * rotCubeMatrix M.nu_pos hR v c ω * R)
      (fun ω (c : CubePair d) ↦ cubeMatrix M.nu_pos c.1.1.2 c.1.1.1 (cube c.1.2.1 c.1.2.2) ω)
      M.P.toMeasure M.P.toMeasure :=
  by
    -- The covariance argument uses only the model's rotation invariance.
    let _ : NeZero d := neZero_of_model M
    let B : (ℤ → ShellField d) → CubePair d → Mat d :=
      fun ω c ↦ cubeMatrix M.nu_pos c.1.1.2 c.1.1.1 (cube c.1.2.1 c.1.2.2) ω
    have hB : Measurable B := by
      refine measurable_pi_iff.mpr fun c ↦ Matrix.measurable_iff.mpr fun i k ↦ ?_
      exact measurable_cubeAverage_of M.nu_pos c.1.1.2 c.1.1.1
        (fun x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu _))
        (cube_isDomain c.1.2.1 c.1.2.2).1.measurableSet c.2 (Pi.single k 1) i
    have heq : (fun ω (c : CubePair d) ↦ R.transpose * rotCubeMatrix M.nu_pos hR v c ω * R) =
        B ∘ envPull R v := by
      funext ω c
      exact rotCubeMatrix_eq_cubeMatrix_envPull M.nu_pos hR v c ω
    rw [heq]
    have henv := measurable_envPull R v
    refine ⟨(hB.comp henv).aemeasurable, hB.aemeasurable, ?_⟩
    rw [← Measure.map_map hB henv, map_envPull M hRot hR v]

end IntermittentField.Provider
