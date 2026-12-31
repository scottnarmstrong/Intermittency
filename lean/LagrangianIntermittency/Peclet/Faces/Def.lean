module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.continuousSolution

/-! # The expectation of Proposition 3.14 (`sections/01-statements.tex:292-297`)

`lifacesE M n m p i` is the expectation `E` of `face_increment_moment` with the face direction `i`
(`i = i₁` there): the average over the cells of the `p`-th moment of the increment across the cell,
averaged over the face written as `x = y + 3^n t'`. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The expectation `E` of `face_increment_moment`, in direction `i`. -/
@[expose] def lifacesE (M : ABKModel d) (n m : ℤ) (p : ℝ) (i : Fin d) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ ξ, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    ∫ t in cube (0 : Vec d) 0,
      |(3 : ℝ) ^ (-n) * (continuousSolution M m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
          (latticePt n y + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
        continuousSolution M m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
          (latticePt n y + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ^ p)
    ∂sphereProb d) ∂M.P.toMeasure

end

end LagrangianIntermittency
