module

import AnomalousScaling.Provider.memLp_freshForcing
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cutoffSum

/-! # `memLp_freshForcing` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The forcing `(k_l − k_{l−g}) ξ` lies in `L²` of a cube of scale `l`. -/
theorem memLp_freshForcing (x : Vec d) (l : ℤ) (g : ℕ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (fun y ↦ matVecMul (cutoffSum l ω y - cutoffSum (l - g) ω y) ξ) 2
      (volume.restrict (cube x l)) :=
  by exact AnomalousScaling.Provider.memLp_freshForcing x l g ω ξ

end

end AnomalousScaling
