module

public import IntermittentField.Exponents.Projections.Coefficients
public import IntermittentField.Exponents.Replacement.Local.Besov
import AnomalousScaling.Prelim.HomogJ.Flux

/-!
# Local estimates for Lemma 8.3: the flux bound

Step 2 of the proof of Lemma 8.3 (sections/08-exponents.tex:119–128). From `exproj_besov` with `H = 0`
(the paper's normalization): `‖P_j (a∇f)‖ ≤ C 3^{j/4} Z σ^{1/2} ‖√ν ∇f‖` on a cube of scale `ℓ`, where
`‖P_j F‖² = cubeBesovNegativeVectorDepthAverage Q F j` is the mean over the cubes of depth `j` of the
squared length of the average of `F`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace IntermittentField

/-- A component of a field has smaller depth averages than the field. -/
theorem exrepl_circ_le_negVec {d : ℕ} (Q : TriadicCube d) (G : Vec d → Vec d) (i : Fin d) (j : ℕ) :
    cubeBesovCircDepthAverage Q 2 (fun p ↦ G p i) j ≤ cubeBesovNegativeVectorDepthAverage Q G j := by
  refine descendantsAverage_le_descendantsAverage Q j fun R _ ↦ ?_
  have h : ‖cubeAverage R (fun p ↦ G p i)‖ ^ (2 : ℝ≥0∞).toReal = (cubeAverageVec R G i) ^ 2 := by
    change ‖cubeAverage R (fun p ↦ G p i)‖ ^ (2 : ℝ≥0∞).toReal = (cubeAverage R (fun p ↦ G p i)) ^ 2
    norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [h]
  exact (Finset.single_le_sum (f := fun b ↦ (cubeAverageVec R G b) ^ 2)
    (fun b _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq
      (Finset.sum_congr rfl fun b _ ↦ pow_two _)

/-- Step 2 of Lemma 8.3: the projections of the flux `a∇f` of a solution on a cube of scale `ℓ`. -/
theorem exrepl_flux_projection (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (ℓ : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x ℓ) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x ℓ), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ Z : ℝ, 0 < σ → 1 + homogErrorS (1 / 32) 1 x ℓ a σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x ℓ), IsDivFormWeakSolutionOn a (rotCube 1 x ℓ) u 0 →
      ∀ j : ℕ,
      √(cubeBesovNegativeVectorDepthAverage (originCube d ℓ)
          (rigidPullVec 1 x fun p ↦ matVecMul (a p) (u.grad p)) j) ≤
        C * (3 : ℝ) ^ ((1 / 4 : ℝ) * j) * Z * √σ *
          √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (u.grad p)) := by
  obtain ⟨C₂, hC₂, H₂⟩ := exproj_besov (d := d)
  refine ⟨√C₂, Real.sqrt_pos.2 hC₂, ?_⟩
  intro x ℓ a ha ν hν hs σ Z hσ hZ u hu j
  set F : Vec d → Vec d := fun p ↦ matVecMul (a p) (u.grad p) with hF
  set D := ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (u.grad p) with hD
  have hD0 : 0 ≤ D := mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  have hE0 : 0 ≤ homogErrorS (1 / 32) 1 x ℓ a σ := homogErrorS_nonneg (by norm_num) ..
  have hZ0 : 0 ≤ Z := by linarith only [hE0, hZ]
  have hbes := H₂ x ℓ a ha ν hν hs 0 (by simp [matTranspose]) σ Z hσ (by simpa only [sub_zero] using hZ) u hu
  simp only [sub_zero] at hbes
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ) * ℓ)) *
      (ENNReal.ofReal σ⁻¹ * besovNegSeminorm (1 / 4) 1 x ℓ F ^ 2) ≤ ENNReal.ofReal (C₂ * Z ^ 2 * D) :=
    le_trans (mul_le_mul' le_rfl le_add_self) hbes
  obtain ⟨hfin, hBF⟩ := exrepl_loc_besov_real (X := besovNegSeminorm (1 / 4) 1 x ℓ F) ℓ
    (inv_pos.2 hσ) (by positivity) h1
  set r : ℝ := (3 : ℝ) ^ ((1 / 4 : ℝ) * ℓ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hwL : MemVectorL2 (rotCube 1 x ℓ) u.grad := MemLp.of_eval fun i ↦ u.gradMemL2 i
  have hpull := besovNegSeminorm_rigidPullVec (one_mem _) (1 / 4) x ℓ (compare_memVectorL2_flux ha hwL)
  have hterm := exrepl_loc_term_le_besov (1 / 4) ℓ (rigidPullVec 1 x F) j
  rw [hpull, ← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hterm
  set G := rigidPullVec 1 x F with hG
  set S := √(cubeBesovNegativeVectorDepthAverage (originCube d ℓ) G j) with hS
  have hD14 : cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) (1 / 4) G j =
      (3 : ℝ) ^ (-(1 / 4 : ℝ) * j) * S := by
    simp only [cubeBesovNegativeVectorDepthSeminorm, Real.rpow_eq_pow, hS]
  have hle : r * ((3 : ℝ) ^ (-(1 / 4 : ℝ) * j) * S) ≤
      r * √(C₂ * Z ^ 2 * D / σ⁻¹) := by
    rw [← hD14]
    exact hterm.trans hBF
  have hsq : √(C₂ * Z ^ 2 * D / σ⁻¹) = √C₂ * Z * √σ * √D := by
    rw [div_inv_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hC₂.le, Real.sqrt_sq hZ0]
    ring
  have h3 := le_of_mul_le_mul_left hle hr0
  rw [hsq] at h3
  have hpow : (3 : ℝ) ^ ((1 / 4 : ℝ) * j) * (3 : ℝ) ^ (-(1 / 4 : ℝ) * j) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  calc S = (3 : ℝ) ^ ((1 / 4 : ℝ) * j) * ((3 : ℝ) ^ (-(1 / 4 : ℝ) * j) * S) := by
        rw [← mul_assoc, hpow, one_mul]
    _ ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * j) * (√C₂ * Z * √σ * √D) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring
