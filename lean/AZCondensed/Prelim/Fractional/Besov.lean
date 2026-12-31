module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
public import Algsuperdiff.Section4.Support.NormalizedL2
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.Sobolev.Foundations.HodgeCubeBridge
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.CoarseGraining.OriginCubeOpenBridge

/-! # Negative Besov norm on cubes

The translated cube partitions are represented by the descendants of the origin cube,
with the field pulled back by translation. The depth is `n-l` in the paper's sum.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Pointwise

namespace AZCondensed.Prelim

/-- The negative Besov norm of `x + □_n`, with its top-scale mean included. -/
@[expose] noncomputable def besovNegNorm {d : ℕ} (s : ℝ) (x : Vec d) (n : ℤ)
    (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (s * n)) *
    (∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-2 * s * j)) *
      ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage (originCube d n)
        (fun y ↦ g (y + x)) j)) ^ (1 / 2 : ℝ)

/-- Equation (3.37) (forcing difference). The negative Besov norm of the forcing difference is
controlled by its normalized Euclidean `L²` norm. -/
theorem besovNegNorm_sub_le_l2 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (n : ℤ) (g g' : Vec d → Vec d),
      MemVectorL2 (cube x n) g → MemVectorL2 (cube x n) g' →
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 4)) *
        besovNegNorm (1 / 4) x n (g - g') ≤
      ENNReal.ofReal (C * normalizedL2On (cube x n)
        (fun y ↦ Real.sqrt (vecNormSq (g y - g' y)))) := by
  let r : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C := (1 - r)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr hr1)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro x n g g' hg hg'
  let Q := originCube d n
  let F : Vec d → Vec d := fun y ↦ (g - g') (y + x)
  have htranslate : cube x n = translateSet x (openCubeSet Q) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, add_comm x z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, add_comm x z⟩
  have hFopen : MemVectorL2 (openCubeSet Q) F := by
    apply memVectorL2_comp_addRight_of_memVectorL2_translateSet (z := x)
    rw [← htranslate]
    exact hg.sub hg'
  have hFcube : MemVectorL2 (cubeSet Q) F := by
    rw [MemVectorL2, volumeMeasureOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hFopen
  have hm := memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet Q hFcube
  let A := cubeAverage Q (fun y ↦ vecNormSq (F y))
  have hA : 0 ≤ A := cubeAverage_nonneg_of_nonneg_on fun y _ ↦ vecNormSq_nonneg (F y)
  have hdepth := cubeBesovNegativeVectorDepthAverage_le_cubeAverage_vecNormSq_of_memLp Q F
  have hs : ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-2 * (1 / 4 : ℝ) * j)) *
        ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage Q F j) ≤ ENNReal.ofReal (C * A) := by
    calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (r ^ j) * ENNReal.ofReal A := by
        apply ENNReal.tsum_le_tsum
        intro j
        have he : (3 : ℝ) ^ (-2 * (1 / 4 : ℝ) * j) = r ^ j := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
          congr 1
          ring
        rw [he]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hdepth j hm))
      _ = _ := by
        simp_rw [ENNReal.ofReal_pow hr0.le]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0.le,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1), ← ENNReal.ofReal_mul hC.le]
  have hscale : ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 4)) *
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * n)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have he : -(n : ℝ) / 4 + 1 / 4 * n = 0 := by ring
    rw [he, Real.rpow_zero, ENNReal.ofReal_one]
  have hnorm : normalizedL2On (cube x n) (fun y ↦ Real.sqrt (vecNormSq (g y - g' y))) = Real.sqrt A := by
    unfold normalizedL2On
    simp_rw [Real.sq_sqrt (vecNormSq_nonneg _)]
    congr 1
    rw [htranslate]
    rw [Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
    rw [← volumeAverage_cubeSet_originCube_eq_openCubeSet]
    exact volumeAverage_cubeSet_eq_cubeAverage Q _
  rw [besovNegNorm, ← mul_assoc, hscale, one_mul, hnorm]
  refine (ENNReal.rpow_le_rpow hs (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le hA) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hC.le]

end AZCondensed.Prelim
