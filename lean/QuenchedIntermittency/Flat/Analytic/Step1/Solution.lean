module

public import QuenchedIntermittency.Flat.Analytic.Step1.Data
public import IntermittentField.Second.Dirichlet.Proj
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.solutionFun
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Frozen.const_isUniformlyElliptic
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_sol

/-! # The solution operator `g ↦ u_g` (`07-flat.tex`, Proposition 9.2, Step 1)

For a uniformly elliptic field `a` on the unit cube `D`, `qiflatS1_sol a ha g` is the value part of
`F(D, 0, g; a)`, the solution in `H^1_0(D)` of `-∇·a∇u = ∇·g`, with the datum `g ∈ X^d` extended
to `ℝ^d` (`qiflatS1_field`) and taken in `L²(D)` (`l2OnUnitCube`). Linearity in `g` holds a.e. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem qiflatS1_memLp (g : Fin d → qiLittleHolder d) :
    MemLp (qiflatS1_field g) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
  sodir_memLp (qiflatS1_continuous_field g).aestronglyMeasurable
    (C := ‖g‖) fun x _ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun i ↦
      by simpa only [Real.norm_eq_abs] using qiflatS1_abs_field_le g x i

omit [NeZero d] in
theorem qiflatS1_field_add_smul (c : ℝ) (g h : Fin d → qiLittleHolder d) :
    qiflatS1_field (c • g + h) = fun x ↦ c • qiflatS1_field g x + qiflatS1_field h x := by
  funext x i
  simp [qiflatS1_field]

omit [NeZero d] in
theorem qiflatS1_l2_add_smul (c : ℝ) (g h : Fin d → qiLittleHolder d) :
    l2OnUnitCube (qiflatS1_field (c • g + h)) =
      c • l2OnUnitCube (qiflatS1_field g) + l2OnUnitCube (qiflatS1_field h) := by
  rw [qiflatS1_field_add_smul]
  rw [sodir_l2_add (F := fun x ↦ c • qiflatS1_field g x) (G := qiflatS1_field h)
    ((qiflatS1_memLp g).const_smul c) (qiflatS1_memLp h), sodir_l2_smul c (qiflatS1_memLp g)]

/-- `g ↦ u_g` is linear, almost everywhere in `D`. -/
theorem qiflatS1_sol_add_smul (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (c : ℝ) (g h : Fin d → qiLittleHolder d) :
    qiflatS1_sol a ha (c • g + h) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ c * qiflatS1_sol a ha g x + qiflatS1_sol a ha h x := by
  have hD := cube_isDomain (0 : Vec d) 0
  have hz := Model.solutionZeroTrace_smul_add hD ha c 0 0 (l2OnUnitCube (qiflatS1_field g))
    (l2OnUnitCube (qiflatS1_field h))
  rw [smul_zero, add_zero, ← qiflatS1_l2_add_smul] at hz
  unfold qiflatS1_sol TwoLevel.solutionFun
  rw [hz, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c • ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0) hD a ha 0
      (l2OnUnitCube (qiflatS1_field g)))) (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0) hD a
      ha 0 (l2OnUnitCube (qiflatS1_field h)))),
    Lp.coeFn_smul c (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0) hD a ha 0
      (l2OnUnitCube (qiflatS1_field g))))] with x h1 h2
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, h1, Pi.add_apply, h2,
    Pi.smul_apply, smul_eq_mul]

end QuenchedIntermittency.Flat
