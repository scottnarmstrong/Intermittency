module

public import AnomalousScaling.Frozen.Defs.conjShell
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.Defs.cellIndex

/-!
# Basic facts about the model objects

The conjugation `conjShell S` of Assumption 1.2 is continuous, so the push-forward in
`IsRotationInvariant` is a genuine one. The inner cube `x + □_{l-2}` and the cells `y + □_n`
of AZ Definition 3.2 (`sections/03-renormalization.tex:43-49`) are measurable subsets of
positive finite volume of the cube they belong to.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `conjShell S` is continuous (as `continuous_rotateAmbient` in the Superdiffusion library). -/
theorem continuous_conjShell (S : Mat d) : Continuous (conjShell S) := by
  have hD := ContinuousMap.continuous_precomp (Z := Mat d) (ShellField.rotateDomainMap S)
  have hD' := ContinuousMap.continuous_precomp (Z := Vec d →L[ℝ] Mat d)
    (ShellField.rotateDomainMap S)
  have hD'' := ContinuousMap.continuous_precomp (Z := Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))
    (ShellField.rotateDomainMap S)
  have h : Continuous (ShellField.rotateAmbient (d := d) S) :=
    ((ContinuousMap.continuous_postcomp (ShellField.rotateValueMap S)).comp
        (hD.comp continuous_fst)).prodMk
      (((ContinuousMap.continuous_postcomp (ShellField.rotateDerivativeContinuousMap S)).comp
          (hD'.comp continuous_snd.fst)).prodMk
        ((ContinuousMap.continuous_postcomp
            (ShellField.rotateSecondDerivativeContinuousMap S)).comp
          (hD''.comp continuous_snd.snd)))
  exact Continuous.subtype_mk (h.comp continuous_subtype_val) fun j ↦ (conjShell S j).2

/-- `conjShell S` is measurable. -/
theorem measurable_conjShell (S : Mat d) : Measurable (conjShell S) :=
  (continuous_conjShell S).measurable

/-- Cubes are measurable. -/
theorem measurableSet_cube (x : Vec d) (l : ℤ) : MeasurableSet (cube x l) :=
  (cube_isDomain x l).1.measurableSet

/-- Cubes have positive volume. -/
theorem volume_cube_pos (x : Vec d) (l : ℤ) : 0 < volume (cube x l) :=
  (cube_isDomain x l).1.measure_pos volume (cube_isDomain x l).2.2

/-- Cubes have finite volume. -/
theorem volume_cube_lt_top (x : Vec d) (l : ℤ) : volume (cube x l) < ⊤ :=
  (cube_isDomain x l).2.1.measure_lt_top

/-- A cube `y + □_k` lies in `x + □_l` when the centres are close enough in every
coordinate. -/
private theorem cube_subset_cube {x y : Vec d} {k l : ℤ}
    (h : ∀ i, |y i - x i| + (1 / 2) * (3 : ℝ) ^ k ≤ (1 / 2) * (3 : ℝ) ^ l) :
    cube y k ⊆ cube x l := by
  intro w hw
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hw ⊢
  intro i
  have h1 := hw i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at h1 ⊢
  have h2 := abs_le.1 (le_sub_iff_add_le.2 (h i))
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- The inner cube `I_V = x + □_{l-2}` lies in `V = x + □_l`. -/
theorem cube_sub_two_subset (x : Vec d) (l : ℤ) : cube x (l - 2) ⊆ cube x l := by
  refine cube_subset_cube fun i ↦ ?_
  rw [sub_self, abs_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by lia)) (by norm_num)

/-- The cell `y + □_n`, `y = 3^n z' ∈ I_V`, lies in the cube `V = x + □_l`, `x = 3^n z`,
`l ≥ n + 2`. -/
theorem cell_subset_cube {n l : ℤ} (hl : n + 2 ≤ l) {z z' : Fin d → ℤ}
    (hz : z' - z ∈ cellIndex d n (l - 2)) :
    cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n ⊆ cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) l := by
  refine cube_subset_cube fun i ↦ ?_
  have h := (mem_openCubeSet_originCube_iff.1 hz) i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub] at h ⊢
  have h1 : |(3 : ℝ) ^ n * (z' i : ℝ) - (3 : ℝ) ^ n * (z i : ℝ)| ≤ (1 / 2) * (3 : ℝ) ^ (l - 2) := by
    rw [← mul_sub, abs_le]
    exact ⟨by linarith only [h.1], h.2.le⟩
  have h2 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (l - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h3 : (3 : ℝ) ^ (l - 2) * 9 = (3 : ℝ) ^ l := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have h4 : (0 : ℝ) < 3 ^ (l - 2) := zpow_pos (by norm_num) _
  linarith only [h1, h2, h3, h4]

end AnomalousScaling
