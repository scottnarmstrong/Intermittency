module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Slopes.Matrix.Power
import AZCondensed.Prelim.Grid.Partition
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The trace of the cell matrix in the signed first variation. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

/-- The cell matrix H, the arithmetic mean of the power-weighted rank-one matrices. -/
@[expose] def observationMatrix (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  ((cellIndex d n (m - 2)).ncard : ℝ)⁻¹ •
    ∑ᶠ j ∈ cellIndex d n (m - 2), powerRankOne p
      (observationVector M n e' obs z m (z + (3 : ℝ) ^ n • fun i ↦ (j i : ℝ)) ω)

private theorem trace_powerRankOne (p : ℝ) (hp : 2 ≤ p) (v : Vec d) :
    Matrix.trace (powerRankOne p v) = vecNorm v ^ p := by
  rw [powerRankOne, Matrix.trace_smul, Matrix.trace_vecMulVec]
  change vecNorm v ^ (p - 2) * vecNormSq v = _
  rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [← Real.rpow_add_of_nonneg (vecNorm_nonneg _) (by linarith : 0 ≤ p - 2) (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  norm_num

theorem trace_observationMatrix (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (hp : 2 ≤ p) (z : Vec d) (m : ℤ) (hm : n + 2 ≤ m)
    (ω : ℤ → ShellField d) :
    Matrix.trace (observationMatrix M n e' obs p z m ω) =
      latticeAverage z n (m - 2) (fun y ↦ vecNorm (observationVector M n e' obs z m y ω) ^ p) := by
  classical
  have hf : (cellIndex d n (m - 2)).Finite := Set.finite_of_ncard_ne_zero (by
    rw [Prelim.ncard_cellIndex (by omega : n ≤ m - 2)]
    positivity)
  rw [observationMatrix, Matrix.trace_smul, latticeAverage, div_eq_inv_mul]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hf, Matrix.trace_sum, trace_powerRankOne p hp,
    smul_eq_mul]

/-- Equation (8.31). The mean trace of H equals the observation moment, using extended expectations
of the nonnegative trace. -/
theorem lintegral_trace_observationMatrix_of_inputs
    (observationMoment_eq :
      ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
        (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
        (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
        (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
        (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
        (obs : Observation d n) (z : Fin d → ℤ),
        observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
        (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
          observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (γ cstar : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) (n m : ℤ) (hm : n + 2 ≤ m)
    (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (zi : Fin d → ℤ) :
    let z : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (zi i : ℝ)
    (∫⁻ ω, ENNReal.ofReal (Matrix.trace (observationMatrix M n e' obs p z m ω)) ∂M.P.toMeasure) =
      (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2) (fun y ↦
        vecNorm (observationVector M n e' obs z m y ω) ^ p)) ∂M.P.toMeasure) ∧
      (∫⁻ ω, ENNReal.ofReal (Matrix.trace (observationMatrix M n e' obs p z m ω)) ∂M.P.toMeasure) =
        observationMoment M n e' obs p m 0 := by
  dsimp only
  simp_rw [trace_observationMatrix M n e' obs p hp _ m hm]
  exact ⟨True.intro, (observationMoment_eq d γ cstar M hM hR n m hm p hp hp' e' he' obs zi).1⟩

end
end AZCondensed.Slopes
