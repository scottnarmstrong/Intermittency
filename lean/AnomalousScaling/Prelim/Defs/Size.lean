module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Model.Core.Facts
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding

/-!
# The normalized size (`d.pre.size`)

AZ `sections/05-preliminaries.tex:297-307`: `δ_k(Q;g)`, the normalized size `𝒩_W(u;g)` and their
monotonicity in the cube. The effective diffusivities `σ̄_k` and the constant `C_δ` enter as
variables.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `δ_k(Q;g) = σ̄_k^{-1} 3^{k/2} [g]_{C^{0,1/2}(Q)}`. -/
@[expose] noncomputable def sizeDelta (σbar : ℤ → ℝ) (k : ℤ) (Q : Set (Vec d))
    (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((σbar k)⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2)) * holderHalfSeminorm Q g

/-- The normalized size `𝒩_W(u;g) = 3^{-l} ‖u - (u)_W‖_{L̲²(W)} + C_δ δ_l(W;g)` on a cube `W` of
scale `l`. -/
@[expose] noncomputable def normalizedSize (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) (W : Set (Vec d))
    (u : Vec d → ℝ) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (cubeOscillation W l u) + ENNReal.ofReal Cδ * sizeDelta σbar l W g

/-- A rotated cube of scale `l` has volume `3^{ld}`. -/
theorem volume_toReal_rotCube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) : (volume (rotCube R x l)).toReal = ((3 : ℝ) ^ l) ^ d := by
  have himage : matVecMul R '' cube x l = matVecMul (matTranspose R) ⁻¹' cube x l :=
    congrFun (Set.image_eq_preimage_of_inverse (matVecMul_transpose_matVecMul hR)
      (matVecMul_matVecMul_transpose hR)) _
  have hmp := measurePreserving_matVecMul_orthogonal (orthogonal_transpose_mem hR)
  rw [rotCube, himage, hmp.measure_preimage (measurableSet_cube x l).nullMeasurableSet, cube,
    measure_vadd, volume_openCubeSet_toReal]
  rfl

/-- `δ` is monotone in the cube, up to the ratio of the diffusivities and the scales. -/
theorem sizeDelta_le_of_subset {σbar : ℤ → ℝ} (hσ : ∀ k, 0 < σbar k) {l' l : ℤ}
    {Q W : Set (Vec d)} (hQW : Q ⊆ W) (g : Vec d → Vec d) :
    sizeDelta σbar l' Q g ≤
      ENNReal.ofReal (σbar l / σbar l' * (3 : ℝ) ^ (-(((l : ℝ) - l') / 2))) *
        sizeDelta σbar l W g := by
  have hl := hσ l
  have hl' := hσ l'
  have h3 : (3 : ℝ) ^ ((l' : ℝ) / 2) =
      (3 : ℝ) ^ (-(((l : ℝ) - l') / 2)) * (3 : ℝ) ^ ((l : ℝ) / 2) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    ring
  have hcoef : (σbar l')⁻¹ * (3 : ℝ) ^ ((l' : ℝ) / 2) =
      σbar l / σbar l' * (3 : ℝ) ^ (-(((l : ℝ) - l') / 2)) *
        ((σbar l)⁻¹ * (3 : ℝ) ^ ((l : ℝ) / 2)) := by
    rw [h3]
    field_simp
  rw [sizeDelta, sizeDelta, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hcoef]
  exact mul_le_mul' le_rfl (holderHalfSeminorm_mono hQW g)

/-- `M(Q;u) ≤ 3^{(l-l')(d+2)/2} M(W;u)` for rotated cubes `Q ⊆ W` of scales `l'`, `l`. -/
theorem cubeOscillation_le_of_subset {R S : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x y : Vec d} {l' l : ℤ}
    (hsub : rotCube R x l' ⊆ rotCube S y l) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (rotCube S y l))) :
    cubeOscillation (rotCube R x l') l' u ≤
      (3 : ℝ) ^ (((l : ℝ) - l') * (d + 2) / 2) * cubeOscillation (rotCube S y l) l u := by
  set Q := rotCube R x l' with hQ
  set W := rotCube S y l with hW
  have hQm : MeasurableSet Q := (rotCube_isDomain hR x l').1.measurableSet
  have hQv : (volume Q).toReal = ((3 : ℝ) ^ l') ^ d := volume_toReal_rotCube hR x l'
  have hWv : (volume W).toReal = ((3 : ℝ) ^ l) ^ d := volume_toReal_rotCube hS y l
  have hQfin : volume Q ≠ ∞ := (rotCube_isDomain hR x l').2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain hS y l).2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin
  have huQ : MemLp u 2 (volume.restrict Q) := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h := Algsuperdiff.Section4.Provider.Regularity.normalizedL2On_sub_average_le_of_subset
    (u := u) hsub hQm
    (hQv ▸ pow_pos (zpow_pos three_pos _) _) hQfin (hWv ▸ pow_pos (zpow_pos three_pos _) _)
    (huQ.integrable one_le_two) huQ.integrable_sq (hu.sub (memLp_const _)).integrable_sq
  have hratio : Real.sqrt ((volume W).toReal / (volume Q).toReal) =
      (3 : ℝ) ^ (((l : ℝ) - l') * d / 2) := by
    rw [hQv, hWv, Real.sqrt_eq_rpow, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
      ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hscale : (3 : ℝ) ^ (-l') * (3 : ℝ) ^ (((l : ℝ) - l') * d / 2) =
      (3 : ℝ) ^ (((l : ℝ) - l') * (d + 2) / 2) * (3 : ℝ) ^ (-l) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  rw [hratio] at h
  refine (mul_le_mul_of_nonneg_left h (zpow_nonneg (by norm_num) _)).trans_eq ?_
  rw [cubeOscillation, ← mul_assoc, ← mul_assoc, hscale]

end AnomalousScaling
