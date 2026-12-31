module

public import QuenchedIntermittency.Flat.Analytic.Step1.Solution
import AnomalousScaling.Frozen.eq_solution_iff
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_lap

/-! # The Laplacian solution `v_g` (`07-flat.tex`, before (e.flat.E))

`v_g` solves `-s Δ v_g = ∇·g` in `H^1_0(D)`: it is the solution of AZ for the constant coefficient
`s Id`, that is `qiflatS1_sol` for `a = s Id`. It is `s⁻¹` times the solution `𝓡 g` for `a = Id` of
*The intermittent field* (`sodirR`), which has the `H^1` bound `sodir_h1_bound`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem qiflatS1_matVecMul_smul_one (s : ℝ) (y : Vec d) :
    matVecMul (s • (1 : Mat d)) y = s • y := by
  change (s • (1 : Mat d)).mulVec y = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- `v_g = s⁻¹ 𝓡 g`, where `𝓡 g = sodirR g` is the solution for `a = Id`. -/
theorem qiflatS1_lap_ae (s : ℝ) (hs : 0 < s) (g : Fin d → qiLittleHolder d) :
    qiflatS1_lap s hs g =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ s⁻¹ * sodirR (qiflatS1_field g) x := by
  have hD := cube_isDomain (0 : Vec d) 0
  have hw : solutionZeroTrace (cube 0 0) hD (fun _ ↦ s • (1 : Mat d))
      (const_isUniformlyElliptic hs _) 0 (l2OnUnitCube (qiflatS1_field g)) =
      s⁻¹ • sodirSol (l2OnUnitCube (qiflatS1_field g)) := by
    symm
    rw [eq_solution_iff]
    intro v
    have h1 := (sodir_eq_iff _ (sodirSol (l2OnUnitCube (qiflatS1_field g)))).1 rfl v
    rw [← h1]
    refine integral_congr_ae ?_
    have hg : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (s⁻¹ • sodirSol (l2OnUnitCube (qiflatS1_field g)))) =
        s⁻¹ • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (sodirSol (l2OnUnitCube (qiflatS1_field g)))) := by simp only [map_smul]
    filter_upwards [Lp.coeFn_smul s⁻¹ (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (sodirSol (l2OnUnitCube (qiflatS1_field g)))))] with x hx
    rw [hg, hx, Pi.smul_apply, zero_add, qiflatS1_matVecMul_smul_one, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul]
  unfold qiflatS1_lap qiflatS1_sol TwoLevel.solutionFun
  rw [hw, map_smul]
  filter_upwards [Lp.coeFn_smul s⁻¹ (ZeroTraceSobolev.toL2 (sodirSol
    (l2OnUnitCube (qiflatS1_field g))))] with x hx
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hx, Pi.smul_apply,
    smul_eq_mul, sodirR_eq]

end QuenchedIntermittency.Flat
