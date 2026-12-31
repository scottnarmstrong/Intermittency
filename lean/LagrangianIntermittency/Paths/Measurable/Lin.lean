module

public import AnomalousScaling.Model.BlockLinear.Linearity

/-!
# The zero-trace correction is linear in the slope (*Lagrangian intermittency*, Lemma 7.3)

`ξ ↦ F(U, ξ, 0; a) − ℓ_ξ` is a linear map `ℝ^d → H¹₀(U)` (AZ, `solutionZeroTrace_smul_add`), so
it is the sum of its values at the coordinate vectors.
-/

public section

open Homogenization DivergenceFormProcess.Form AnomalousScaling

namespace LagrangianIntermittency.Paths

variable {d : ℕ} [NeZero d]

/-- The zero-trace correction as a linear map of the slope. -/
private noncomputable def zeroTraceLin {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) : Vec d →ₗ[ℝ] ZeroTraceSobolev U where
  toFun ξ := solutionZeroTrace U hU a ha ξ 0
  map_add' ξ η := by
    simpa using Model.solutionZeroTrace_smul_add hU ha 1 ξ η 0 0
  map_smul' c ξ := by
    have h0 : solutionZeroTrace U hU a ha 0 0 = 0 := by
      have := Model.solutionZeroTrace_smul_add hU ha 1 0 0 0 0
      simpa using this
    simpa [h0] using Model.solutionZeroTrace_smul_add hU ha c ξ 0 0 0

/-- `F(U, ξ, 0; a) − ℓ_ξ = ∑_i ξ_i (F(U, e_i, 0; a) − ℓ_{e_i})`. -/
theorem solutionZeroTrace_eq_sum {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    solutionZeroTrace U hU a ha ξ 0 =
      ∑ i, ξ i • solutionZeroTrace U hU a ha (Pi.single i 1) 0 := by
  have := (zeroTraceLin hU ha).pi_apply_eq_sum_univ ξ
  refine this.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h : (fun j ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  simp only [zeroTraceLin, LinearMap.coe_mk, AddHom.coe_mk, h]

end LagrangianIntermittency.Paths
