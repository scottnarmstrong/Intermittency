module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cutoffSum
import AnomalousScaling.Model.BlockTyping.Basic

/-! Proof of the theorem `memLp_freshForcing`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem memLp_freshForcing (x : Vec d) (l : ℤ) (g : ℕ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (fun y ↦ matVecMul (cutoffSum l ω y - cutoffSum (l - g) ω y) ξ) 2
      (volume.restrict (cube x l)) := by
  exact Model.memLp_freshForcing x l g ω ξ

end

end AnomalousScaling.Provider
