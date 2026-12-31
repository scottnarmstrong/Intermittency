module

public import AnomalousScaling.Model.Core.Solution
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.LocalStability.Defs.Field
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AnomalousScaling.Frozen.memLp_affine_sub
import AnomalousScaling.Model.BlockLinear.CompareSlope

/-!
# The modified solutions, the modified slope and the modified mean

AZ Definition 12.1(c), `sections/12-local-stability.tex:43`: `ũ[ξ] = F(□_m, ξ, 0; ã_m)`,
`ṽ[ξ] = F(W, (I + T_z)ξ, 0; ã_L)`, `Σ̃_i ξ = ∇ℓ(ũ[ξ] - ṽ[ξ], W')` and
`X̃_i = E[Σ̃_i | 𝓕_{≤L'}]`.

`ũ` and `ṽ` are `solutionZeroTrace` (the solution minus its affine boundary datum) at the fields
of `AnomalousScaling.LocalStability.Defs.Field`. `compareSlope` is the matrix `ξ ↦ ∇ℓ(u[ξ] - v[ξ], W')` for
arbitrary elliptic fields on `U ⊇ W ⊇ W'`; `modifiedSlope` is `Σ̃_i`. The fresh matrix `T_z` of
the block is an argument.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ} [NeZero d]

section Compare

variable {U W W' : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
  (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
  (hW' : IsOpen W' ∧ Bornology.IsBounded W' ∧ W'.Nonempty) (h₁ : W' ⊆ W) (h₂ : W ⊆ U)
  {aU : CoeffField d} (haU : IsUniformlyElliptic U aU)
  {aW : CoeffField d} (haW : IsUniformlyElliptic W aW) (T : Mat d)

/-- The function `u[ξ] - v[ξ]` on `W'`, where `u[ξ] = F(U, ξ, 0; a_U)` and
`v[ξ] = F(W, (I + T)ξ, 0; a_W)`. -/
noncomputable def compareDifference (ξ : Vec d) : ScalarL2 W' :=
  (memLp_affine_sub h₁ h₂ hW'.2.1 ξ (matVecMul (1 + T) ξ)
    (ZeroTraceSobolev.toL2 (solutionZeroTrace U hU aU haU ξ 0))
    (ZeroTraceSobolev.toL2 (solutionZeroTrace W hW aW haW (matVecMul (1 + T) ξ) 0))).toLp _

theorem coeFn_compareDifference (ξ : Vec d) :
    compareDifference hU hW hW' h₁ h₂ haU haW T ξ =ᵐ[volume.restrict W'] fun x ↦
      vecDot ξ x + ZeroTraceSobolev.toL2 (solutionZeroTrace U hU aU haU ξ 0) x -
        (vecDot (matVecMul (1 + T) ξ) x +
          ZeroTraceSobolev.toL2 (solutionZeroTrace W hW aW haW (matVecMul (1 + T) ξ) 0) x) :=
  MemLp.coeFn_toLp _

/-- `ξ ↦ ∇ℓ(u[ξ] - v[ξ], W')` is given by a unique matrix. -/
theorem existsUnique_compareSlope :
    ∃! S : Mat d, ∀ ξ, matVecMul S ξ =
      affineSlope W' hW' (compareDifference hU hW hW' h₁ h₂ haU haW T ξ) :=
  Model.existsUnique_affineSlope_solution_sub hU hW hW' h₁ h₂ haU haW (1 + T) fun ξ ↦
    memLp_affine_sub h₁ h₂ hW'.2.1 ξ (matVecMul (1 + T) ξ) _ _

/-- The matrix `S` with `S ξ = ∇ℓ(u[ξ] - v[ξ], W')`. -/
noncomputable def compareSlope : Mat d :=
  Classical.choose (existsUnique_compareSlope hU hW hW' h₁ h₂ haU haW T)

/-- The characterization of `compareSlope`. -/
theorem eq_compareSlope_iff (S : Mat d) :
    S = compareSlope hU hW hW' h₁ h₂ haU haW T ↔ ∀ ξ, matVecMul S ξ =
      affineSlope W' hW' (compareDifference hU hW hW' h₁ h₂ haU haW T ξ) := by
  have h := Classical.choose_spec (existsUnique_compareSlope hU hW hW' h₁ h₂ haU haW T)
  exact ⟨fun hS ↦ hS ▸ h.1, h.2 S⟩

end Compare

variable {ν : ℝ} {σbar : ℤ → ℝ} {L' L m : ℤ} {z z' : Vec d}

/-- The modified slope `Σ̃_i` of `W = z + □_L` and `W' = z' + □_{L'}` in `□_m`, with the fresh
matrix `T = T_z(ω)`. The two bounds on the comparators `σ̄_l` make the modified fields
uniformly elliptic, so that `ũ` and `ṽ` exist. -/
@[expose] noncomputable def modifiedSlope (hν : 0 < ν) (hlo : ∃ c > 0, ∀ l, c ≤ σbar l)
    (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B) (h₁ : cube z' L' ⊆ cube z L)
    (h₂ : cube z L ⊆ cube (0 : Vec d) m) (T : Mat d) (ω : ℤ → ShellField d) : Mat d :=
  compareSlope (cube_isDomain 0 m) (cube_isDomain z L) (cube_isDomain z' L') h₁ h₂
    (isUniformlyElliptic_patchCoeffFine (W' := cube z' L') (L := L) (m := m) (ω := ω) hν hlo hhi
      (cube_isDomain 0 m).2.1)
    (isUniformlyElliptic_patchCoeff (W' := cube z' L') (L := L) (ω := ω) hν hlo hhi
      (cube_isDomain z L).2.1) T

/-- The modified mean `X̃_i = E[Σ̃_i | 𝓕_{≤L'}]`, on the completed probability space. -/
@[expose] noncomputable def modifiedMean (M : ABKModel d) (hlo : ∃ c > 0, ∀ l, c ≤ σbar l)
    (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B) (h₁ : cube z' L' ⊆ cube z L)
    (h₂ : cube z L ⊆ cube (0 : Vec d) m) (T : (ℤ → ShellField d) → Mat d) :
    (ℤ → ShellField d) → Mat d :=
  condExp (sigmaLE M L' Set.univ) M.P.toMeasure.completion
    fun ω ↦ modifiedSlope M.nu_pos hlo hhi h₁ h₂ (T ω) ω

end AnomalousScaling.LocalStability
