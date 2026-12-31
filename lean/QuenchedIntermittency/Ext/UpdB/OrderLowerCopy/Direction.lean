module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
import AnomalousScaling.LocalStability.Exact.Readout
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Measurability.Cutoff

/-! # The direction of the grown slope

Section 11, Steps 6g and 6h(5) (`12-order.tex:360, 400`). For the solution `u` in `y + □_0` of the equation
with the field `a_0(ω)` and the affine data `e₁`, `growthSlope` is the slope of `u` on `□_i`, and
`growthDirection` is the unit vector `ζ̂` in its direction (`e₁` if the slope vanishes). Both are measurable
in the shells, so that `ζ̂(ω')` is `σ(ω')`-measurable.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.LocalStability QuenchedIntermittency.OrderBlock
open DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace

namespace QuenchedIntermittency.OrderLowerCopy

variable {d : ℕ} [NeZero d]

/-- The slope on `□_i` of the solution in `y + □_0` for the field `a_0(ω)` and the data `e₁`. -/
@[expose] noncomputable def growthSlope (M : ABKModel d) (y : Vec d) (i : ℤ) (ω : ℤ → ShellField d) :
    Vec d :=
  cubeSlope 0 i (TwoLevel.solutionFun (cube y 0) (cube_isDomain y 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain y 0).2.1) (basisVec 0) 0)

open scoped Classical in
/-- The unit vector `ζ̂` in the direction of `growthSlope`, and `e₁` if the slope is zero. -/
@[expose] noncomputable def growthDirection (M : ABKModel d) (y : Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) : Vec d :=
  if vecNorm (growthSlope M y i ω) = 0 then basisVec 0 else
    (vecNorm (growthSlope M y i ω))⁻¹ • growthSlope M y i ω

omit [NeZero d] in
/-- The slope of the restriction to a cube of an element of `L²(U)` is a continuous function of it. -/
private theorem exists_inner_eq_slope {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    {z : Vec d} {i : ℤ} (hsub : cube z i ⊆ U) (j : Fin d) :
    ∃ g : ScalarL2 U, ∀ (v : ScalarL2 U) (_ : MemLp v 2 (volume.restrict (cube z i))),
      cubeSlope z i v j = ⟪g, v⟫ := by
  have hm : MeasurableSet (cube z i) := (cube_isDomain z i).1.measurableSet
  have h : MemLp ((cube z i).indicator (readoutDensity z i (basisVec j))) 2 (volume.restrict U) :=
    ((memLp_readoutDensity z i (basisVec j)).restrict U).indicator hm
  refine ⟨h.toLp _, fun v hv ↦ ?_⟩
  have h1 := integral_readoutDensity_mul_eq_vecDot_affineSlope (cube_isDomain z i) (hv.toLp _)
    (basisVec j)
  rw [vecDot_basisVec_left] at h1
  rw [cubeSlope_eq hv, ← h1, L2.inner_def]
  have h2 : ∫ x in cube z i, readoutDensity z i (basisVec j) x * hv.toLp _ x =
      ∫ x in cube z i, readoutDensity z i (basisVec j) x * v x :=
    integral_congr_ae (hv.coeFn_toLp.mono fun _ hx ↦ congrArg (_ * ·) hx)
  have h3 : ∫ x in cube z i, readoutDensity z i (basisVec j) x * v x =
      ∫ x in U, (cube z i).indicator (fun x ↦ readoutDensity z i (basisVec j) x * v x) x := by
    rw [setIntegral_indicator hm, Set.inter_eq_right.2 hsub]
  rw [h2, h3]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]
  by_cases hxc : x ∈ cube z i
  · simp [Set.indicator_of_mem hxc, mul_comm]
  · simp [Set.indicator_of_notMem hxc]

omit [NeZero d] in
private theorem memLp_linear (z : Vec d) (i : ℤ) (ξ : Vec d) :
    MemLp (fun x ↦ vecDot ξ x) 2 (volume.restrict (cube z i)) := by
  refine (memLp_affine z i 0 ξ).congr_norm ?_ (ae_of_all _ fun x ↦ ?_)
  · have : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
    exact this.aestronglyMeasurable
  · exact congrArg norm (zero_add (vecDot ξ x))

/-- The slope of the solution is measurable in the shells. -/
theorem measurable_growthSlope (M : ABKModel d) {y : Vec d} {i : ℤ} (hsub : cube 0 i ⊆ cube y 0) :
    Measurable (growthSlope M y i) := by
  have : IsFiniteMeasure (volume.restrict (cube y 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain y 0).2.1.measure_lt_top.ne
  have hsol := stronglyMeasurable_solutionZeroTrace_of_prod (cube_isDomain y 0)
    (a := fun ω : ℤ → ShellField d ↦ coeffField M.nu 0 ω)
    (fun a b ↦ measurable_coeffField_prod M.nu 0 a b fun x ↦
      (measurable_apply_entry x a b).comp (measurable_coeffField M.nu 0))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain y 0).2.1)
    (ξ := fun _ ↦ basisVec 0) measurable_const 0
  refine measurable_pi_iff.2 fun j ↦ ?_
  obtain ⟨g, hg⟩ := exists_inner_eq_slope hsub j
  have hLp (v : ScalarL2 (cube y 0)) : MemLp v 2 (volume.restrict (cube 0 i)) :=
    (Lp.memLp v).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hlin := memLp_linear (0 : Vec d) i (basisVec 0)
  have h (ω : ℤ → ShellField d) : growthSlope M y i ω j =
      cubeSlope 0 i (fun x ↦ vecDot (basisVec 0) x) j +
        ⟪g, ZeroTraceSobolev.toL2 (solutionZeroTrace (cube y 0) (cube_isDomain y 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω
            (cube_isDomain y 0).2.1) (basisVec 0) 0)⟫ := by
    rw [← hg _ (hLp _)]
    exact congrFun (cubeSlope_add hlin (hLp _)) j
  rw [funext h]
  exact ((continuous_const.inner ZeroTraceSobolev.toL2.continuous).comp_stronglyMeasurable
    hsol).measurable.const_add _

/-- `ζ̂` is measurable in the shells. -/
theorem measurable_growthDirection (M : ABKModel d) {y : Vec d} {i : ℤ} (hsub : cube 0 i ⊆ cube y 0) :
    Measurable (growthDirection M y i) := by
  have h := measurable_growthSlope M hsub
  have hn : Measurable fun ω ↦ vecNorm (growthSlope M y i ω) := by
    have : Measurable (vecNorm : Vec d → ℝ) := by
      unfold vecNorm
      fun_prop
    exact this.comp h
  exact Measurable.ite (hn (measurableSet_singleton 0)) measurable_const (hn.inv.smul h)

/-- `ζ̂` is a unit vector. -/
theorem vecNorm_growthDirection (M : ABKModel d) (y : Vec d) (i : ℤ) (ω : ℤ → ShellField d) :
    vecNorm (growthDirection M y i ω) = 1 := by
  rw [growthDirection]
  split_ifs with h
  · simp [vecNorm, EuclideanSpace.norm_eq, basisVec_apply]
  · change ‖WithLp.toLp 2 ((vecNorm (growthSlope M y i ω))⁻¹ • growthSlope M y i ω)‖ = 1
    rw [WithLp.toLp_smul, norm_smul, norm_inv, vecNorm, norm_norm]
    exact inv_mul_cancel₀ h

/-- The slope is its norm times `ζ̂`, if it is not zero. -/
theorem vecNorm_smul_growthDirection (M : ABKModel d) {y : Vec d} {i : ℤ} {ω : ℤ → ShellField d}
    (h : vecNorm (growthSlope M y i ω) ≠ 0) :
    vecNorm (growthSlope M y i ω) • growthDirection M y i ω = growthSlope M y i ω := by
  rw [growthDirection, ite_eq_right h, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- `ζ̂(ω')` is measurable for `σ(ω') ∨ 𝒰(ω)`, for every σ-algebra `𝒰`. -/
theorem measurable_growthDirection_fst (M : ABKModel d) {y : Vec d} {i : ℤ}
    (hsub : cube 0 i ⊆ cube y 0) (U : MeasurableSpace (ℤ → ShellField d)) :
    Measurable[MeasurableSpace.pi.prod U]
      fun q : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ growthDirection M y i q.1 :=
  (measurable_growthDirection M hsub).comp (@measurable_fst _ _ MeasurableSpace.pi U)

end QuenchedIntermittency.OrderLowerCopy
