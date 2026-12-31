module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.const_isUniformlyElliptic
public import AnomalousScaling.Frozen.memLp_freshForcing
public import Homogenization.CoarseGraining.Definitions

/-! # `freshAverage` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `(∇F(V, ξ, (k_l − k_{l−g})ξ; σ̄_{l−g} I) − ξ)_D` for the cube `V = x + □_l`. -/
def freshAverage (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d :=
  haveI := neZero_of_model M
  volumeAverageVec D fun y ↦ solutionGrad (cube x l) (cube_isDomain x l)
    (fun _ ↦ sigmaBar M (l - g) • (1 : Mat d))
    (const_isUniformlyElliptic (Annealed.sigmaBar M (l - g)).2 _) ξ
    ((memLp_freshForcing x l g ω ξ).toLp _) y - ξ

end

end AnomalousScaling
