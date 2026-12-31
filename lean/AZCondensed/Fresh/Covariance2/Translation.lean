module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Fresh.Covariance.PointTranslation
import AZCondensed.Fresh.Covariance.Translation

/-! Translation of the finite-volume shell tensor. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions
open AZCondensed.Fresh.Covariance
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem shell_cube_translate (z : Vec d) (m : ℤ) :
    cube z m = translateSet z (cube 0 m) := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  simp only [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_zero, zero_add,
    neg_add_eq_sub]

private theorem oneShellTensor_translate_ae (z : Vec d) (m : ℤ) (j : ShellField d)
    (i l : Fin d) :
    ∀ᵐ y ∂volume.restrict (cube z m),
      oneShellTensor z m j y i l =
        oneShellTensor 0 m (ShellField.translate z j) (y - z) i l := by
  let U := cube (0 : Vec d) m
  let V := translateSet z U
  have hV : cube z m = V := shell_cube_translate z m
  let e : Vec d := Pi.single l 1
  let f (y : Vec d) := matVecMul (ShellField.translate z j y) e
  let g (y : Vec d) := matVecMul (j y) e
  have hfcont : Continuous f := by
    refine continuous_pi fun a ↦ ?_
    change Continuous (fun y ↦ ∑ k, ShellField.translate z j y a k * e k)
    exact continuous_finsetSum _ fun k _ ↦
      (((continuous_apply k).comp ((continuous_apply a).comp
        (ShellField.translate z j).1.1.continuous)).mul continuous_const)
  have hgcont : Continuous g := by
    refine continuous_pi fun a ↦ ?_
    change Continuous (fun y ↦ ∑ k, j y a k * e k)
    exact continuous_finsetSum _ fun k _ ↦
      (((continuous_apply k).comp ((continuous_apply a).comp
        j.1.1.continuous)).mul continuous_const)
  have hU₀ : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(isOpen_openCubeSet _).vadd _, (isBounded_openCubeSet _).vadd _⟩
  have hmem {S : Set (Vec d)} (hS : Bornology.IsBounded S)
      {u : Vec d → Vec d} (hu : Continuous u) : MemLp u 2 (volume.restrict S) := by
    let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hS.isCompact_closure.exists_bound_of_continuousOn hu.continuousOn
    exact MemLp.of_bound hu.aestronglyMeasurable C (ae_restrict_of_ae_restrict_of_subset
      subset_closure (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  have hI (S : Set (Vec d)) : IsUniformlyElliptic S (fun _ ↦ (1 : Mat d)) := by
    refine ⟨fun a b ↦ memLp_top_const ((1 : Mat d) a b), 1, one_pos,
      ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
    rw [show matVecMul (1 : Mat d) ζ = ζ from Matrix.one_mulVec ζ, one_mul, vecNormSq]
  have hf := hmem hU₀.2 hfcont
  have hentry (S : Set (Vec d)) (hS : IsOpen S ∧ Bornology.IsBounded S)
      (hg : MemLp g 2 (volume.restrict S)) (hSV : S = V) :
      ∀ᵐ y ∂volume.restrict S,
        solutionGrad S hS (fun _ ↦ 1) (hI S) 0 (hg.toLp g) y i =
          solutionGrad U hU₀ (fun _ ↦ 1) (hI U) 0 (hf.toLp f) (y - z) i := by
    subst S
    have hfg : ∀ᵐ y ∂volume.restrict V, hg.toLp g y = hf.toLp f (y - z) := by
      have hmp := measurePreserving_subRight_restrict_translateSet z U
      filter_upwards [hg.coeFn_toLp, hmp.quasiMeasurePreserving.ae hf.coeFn_toLp]
        with y hgy hfy
      rw [hgy, hfy]
      simp only [f, g, ShellField.translate_apply, sub_add_cancel]
    exact (solutionGrad_translate z hU₀ hS (fun _ ↦ (1 : Mat d))
      (hI U) (hI V) 0 (hf.toLp f) (hg.toLp g) hfg).mono (fun _ hEq ↦ congrFun hEq i)
  have hc : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨(isOpen_openCubeSet _).vadd _, (isBounded_openCubeSet _).vadd _⟩
  simpa only [oneShellTensor, solutionGrad, zero_add] using hentry (cube z m) hc (hmem hc.2 hgcont) hV

/-- Lemma 4.3 (translation). Translating the cube and its evaluation point translates the input
shell. -/
theorem one_shell_tensor_at_translate_center (z : Vec d) (m : ℤ) (j : ShellField d) :
    oneShellTensorAt z m j
        ⟨z, (mem_cube_and_margin_of_norm_le z z m (by
          rw [sub_self, norm_zero]
          positivity)).1⟩ =
      oneShellTensorAt 0 m (ShellField.translate z j)
        ⟨0, (mem_cube_and_margin_of_norm_le (0 : Vec d) 0 m (by
          rw [sub_self, norm_zero]
          positivity)).1⟩ := by
  ext i l
  have hV := shell_cube_translate z m
  have hi := oneShellTensor_translate_ae z m j i l
  rw [hV] at hi
  have hOpen : IsOpen (translateSet z (cube 0 m)) := hV ▸ (isOpen_openCubeSet _).vadd _
  have hz : z ∈ translateSet z (cube 0 m) := by
    rw [← hV]
    exact (mem_cube_and_margin_of_norm_le z z m (by
      rw [sub_self, norm_zero]
      positivity)).1
  simpa only [oneShellTensorAt, sub_self] using shrinkingAverageLimit_translate z hi hOpen hz

end AZCondensed
