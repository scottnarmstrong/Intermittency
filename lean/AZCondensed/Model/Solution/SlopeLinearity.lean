module

public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshSolutionFun
import AZCondensed.Prelim.DirichletMap.Linearity

/-! Linearity of the response and affine-fit slope. Proofs. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise BigOperators

namespace AZCondensed

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

theorem freshSolutionZeroTrace_smul_add (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d)
    (c : ℝ) (ξ η : Vec d) : freshSolutionZeroTrace M z m g ω (c • ξ + η) =
      c • freshSolutionZeroTrace M z m g ω ξ + freshSolutionZeroTrace M z m g ω η := by
  have := neZero_of_model M
  unfold freshSolutionZeroTrace
  dsimp only
  rw [← (DirichletMap.solution_smul_add (d := d) _ _ _ _ _ _ _).1]
  congr 1
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  congr 1
  funext y
  exact (Matrix.mulVec_add _ _ _).trans (congrArg (· + _) (Matrix.mulVec_smul _ _ _))

/-- An `ℝ`-linear-up-to-null-sets family of `L²(V)` functions has a linear affine slope on `V' ⊆ V`. -/
theorem affineSlope_linear (V : Set (Vec d)) (x : Vec d) (i : ℤ) (hV : cube x i ⊆ V)
    (G : Vec d → Vec d → ℝ) (hG : ∀ ξ, MemLp (G ξ) 2 (volume.restrict V))
    (hlin : ∀ (c : ℝ) (ξ η : Vec d), G (c • ξ + η) =ᵐ[volume.restrict V] fun y ↦ c * G ξ y + G η y)
    (c : ℝ) (ξ η : Vec d) :
    affineSlope x i (G (c • ξ + η)) = c • affineSlope x i (G ξ) + affineSlope x i (G η) := by
  have hb : Bornology.IsBounded (cube x i) := (isBounded_openCubeSet _).vadd x
  have : IsFiniteMeasure (volume.restrict (cube x i)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hI : ∀ (ζ : Vec d) (k : Fin d), Integrable (fun y ↦ G ζ y * (y k - x k)) (volume.restrict (cube x i)) := by
    intro ζ k
    have hc : Continuous fun y : Vec d ↦ y k - x k := (continuous_apply k).sub continuous_const
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    have hm : MemLp (fun y : Vec d ↦ y k - x k) 2 (volume.restrict (cube x i)) :=
      MemLp.of_bound hc.aestronglyMeasurable C
        (ae_restrict_of_ae_restrict_of_subset subset_closure
          (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
    exact MemLp.integrable_mul ((hG ζ).mono_measure (Measure.restrict_mono hV le_rfl)) hm
  funext k
  have hae := ae_mono (Measure.restrict_mono hV le_rfl) (hlin c ξ η)
  have key : (∫ y in cube x i, G (c • ξ + η) y * (y k - x k)) =
      c * (∫ y in cube x i, G ξ y * (y k - x k)) + ∫ y in cube x i, G η y * (y k - x k) := by
    rw [← integral_const_mul, ← integral_add ((hI ξ k).const_mul c) (hI η k)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy]; ring
  change 12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ y in cube x i, G (c • ξ + η) y * (y k - x k)) =
    c * (12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ y in cube x i, G ξ y * (y k - x k))) +
      12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ y in cube x i, G η y * (y k - x k))
  rw [key]; ring

/-- A map linear in this sense is the matrix with its values at basis vectors as columns. -/
theorem matVecMul_of_linear_columns (A : Vec d → Vec d)
    (hA : ∀ (c : ℝ) (ξ η : Vec d), A (c • ξ + η) = c • A ξ + A η) (ξ : Vec d) :
    matVecMul (fun i j ↦ A (Pi.single j 1) i : Mat d) ξ = A ξ := by
  have h0 : A 0 = 0 := by simpa using hA 1 0 0
  let L : Vec d →ₗ[ℝ] Vec d :=
    { toFun := A
      map_add' := fun a b ↦ by simpa using hA 1 a b
      map_smul' := fun c a ↦ by simpa [h0] using hA c a 0 }
  have h : ξ = ∑ j, ξ j • (Pi.single j 1 : Vec d) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : A ξ = ∑ j, ξ j • A (Pi.single j 1) := by
    change L ξ = ∑ j, ξ j • L (Pi.single j 1)
    conv_lhs => rw [h]
    simp only [map_sum, map_smul]
  rw [h2]
  funext i
  rw [Finset.sum_apply]
  change ∑ j, A (Pi.single j 1) i * ξ j = _
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem vecDot_memLp_cube (ξ z : Vec d) (l : ℤ) :
    MemLp (fun x ↦ vecDot ξ x) 2 (volume.restrict (cube z l)) := by
  have hb : Bornology.IsBounded (cube z l) := (isBounded_openCubeSet _).vadd z
  have : IsFiniteMeasure (volume.restrict (cube z l)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hc : Continuous fun x : Vec d ↦ vecDot ξ x :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  obtain ⟨C, hC⟩ := ((isBounded_openCubeSet _).vadd z :
    Bornology.IsBounded (cube z l)).isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C
    (ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))

theorem vecDot_smul_add_left (c : ℝ) (ξ η x : Vec d) :
    vecDot (c • ξ + η) x = c * vecDot ξ x + vecDot η x := by
  change dotProduct (c • ξ + η) x = c * dotProduct ξ x + dotProduct η x
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem matVecMul_smul_add (A : Mat d) (c : ℝ) (ξ η : Vec d) :
    matVecMul A (c • ξ + η) = c • matVecMul A ξ + matVecMul A η := by
  change A.mulVec _ = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl

theorem zeroTrace_toL2_smul_add_ae (a b w : ZeroTraceSobolev U) (c : ℝ) (h : w = c • a + b) :
    (ZeroTraceSobolev.toL2 w : Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ c * ZeroTraceSobolev.toL2 a x + ZeroTraceSobolev.toL2 b x := by
  subst h
  simp only [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c • ZeroTraceSobolev.toL2 a) (ZeroTraceSobolev.toL2 b),
    Lp.coeFn_smul c (ZeroTraceSobolev.toL2 a)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]

theorem harmonicCubeFun_memLp (M : ABKModel d) (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (harmonicCubeFun M z m ω ξ) 2 (volume.restrict (cube z m)) := by
  have := neZero_of_model M
  exact (vecDot_memLp_cube ξ z m).add (Lp.memLp _)

theorem harmonicCubeFun_lin (M : ABKModel d) (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d)
    (c : ℝ) (ξ η : Vec d) : harmonicCubeFun M z m ω (c • ξ + η) =ᵐ[volume.restrict (cube z m)]
      fun x ↦ c * harmonicCubeFun M z m ω ξ x + harmonicCubeFun M z m ω η x := by
  have := neZero_of_model M
  have hU : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have h := (DirichletMap.solution_smul_add hU (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) c ξ η 0 0).1
  rw [smul_zero, zero_add] at h
  filter_upwards [zeroTrace_toL2_smul_add_ae _ _ _ c h] with x hx
  change vecDot (c • ξ + η) x + _ = c * (vecDot ξ x + _) + (vecDot η x + _)
  rw [hx, vecDot_smul_add_left]; ring

theorem freshSolutionFun_lin (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d)
    (c : ℝ) (ξ η : Vec d) : freshSolutionFun M z m g ω (c • ξ + η) =ᵐ[volume.restrict (cube z m)]
      fun x ↦ c * freshSolutionFun M z m g ω ξ x + freshSolutionFun M z m g ω η x := by
  filter_upwards [zeroTrace_toL2_smul_add_ae _ _ _ c (freshSolutionZeroTrace_smul_add M z m g ω c ξ η)] with x hx
  change vecDot (c • ξ + η) x + _ = c * (vecDot ξ x + _) + (vecDot η x + _)
  rw [hx, vecDot_smul_add_left]; ring

end

end AZCondensed
