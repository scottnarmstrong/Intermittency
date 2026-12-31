module

public import SpontaneousStochasticity.BlockDuality.Besov
import Homogenization.Besov.Localization
import Homogenization.Besov.Poincare.Projection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact averaging on tiles and the square-root loss on a subcube -/

public section

namespace SpontaneousStochasticity.BlockDuality

open Homogenization MeasureTheory
open scoped ENNReal

/-- Pair a scalar test and a vector load using the normalized parent measure. -/
@[expose] noncomputable def blockPairing {d : ℕ} (Q : Homogenization.TriadicCube d)
    (g : Vec d → ℝ) (w : Vec d → Vec d) : HilbertVec d :=
  ∫ x, g x • HilbertVec.ofVec (w x) ∂normalizedCubeMeasure Q

private theorem blockPairing_eq_volume_inv_smul {d : ℕ} (Q : Homogenization.TriadicCube d)
    (g : Vec d → ℝ) (w : Vec d → Vec d) :
    blockPairing Q g w = (cubeVolume Q)⁻¹ •
      ∫ x in cubeSet Q, g x • HilbertVec.ofVec (w x) ∂volume := by
  rw [blockPairing, normalizedCubeMeasure, cubeMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (cubeVolume_pos Q).le)]

private theorem block_average_hilbert {d : ℕ} (R : Homogenization.TriadicCube d)
    (w : Vec d → Vec d)
    (hw : IntegrableOn (fun x => HilbertVec.ofVec (w x)) (cubeSet R) volume) :
    ∫ x in cubeSet R, HilbertVec.ofVec (w x) ∂volume =
      cubeVolume R • HilbertVec.ofVec (cubeAverageVec R w) := by
  apply (HilbertVec.continuousLinearEquivVec d).injective
  funext i
  let L : HilbertVec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  change L (∫ x in cubeSet R, HilbertVec.ofVec (w x) ∂volume) =
    cubeVolume R * cubeAverage R (fun x => w x i)
  rw [← L.integral_comp_comm hw]
  change (∫ x in cubeSet R, w x i ∂volume) = _
  rw [cubeAverage, ← mul_assoc, mul_inv_cancel₀ (cubeVolume_pos R).ne', one_mul]

/-- A test constant on depth-`j` tiles pairs with exactly their vector averages, each with weight
the reciprocal tile count. -/
theorem blockPairing_eq_tileSum {d : ℕ} (Q : Homogenization.TriadicCube d)
    (j : ℕ) (g : Vec d → ℝ) (w : Vec d → Vec d)
    (hw : IntegrableOn (fun x => HilbertVec.ofVec (w x)) (cubeSet Q) volume)
    (c : Homogenization.TriadicCube d → ℝ)
    (hc : ∀ R ∈ descendantsAtDepth Q j, Set.EqOn g (fun _ => c R) (cubeSet R)) :
    blockPairing Q g w = ((descendantsAtDepth Q j).card : ℝ)⁻¹ •
      ∑ R ∈ descendantsAtDepth Q j, c R • HilbertVec.ofVec (cubeAverageVec R w) := by
  have heq (R) (hR : R ∈ descendantsAtDepth Q j) :
      Set.EqOn (fun x => c R • HilbertVec.ofVec (w x))
        (fun x => g x • HilbertVec.ofVec (w x)) (cubeSet R) :=
    fun x hx => by
      change c R • HilbertVec.ofVec (w x) = g x • HilbertVec.ofVec (w x)
      rw [show g x = c R from hc R hR hx]
  have hwR (R) (hR : R ∈ descendantsAtDepth Q j) :
      IntegrableOn (fun x => HilbertVec.ofVec (w x)) (cubeSet R) volume :=
    hw.mono_set (cubeSet_subset_of_mem_descendantsAtDepth hR)
  have hgR (R) (hR : R ∈ descendantsAtDepth Q j) :
      IntegrableOn (fun x => g x • HilbertVec.ofVec (w x)) (cubeSet R) volume :=
    IntegrableOn.congr_fun ((hwR R hR).smul (c R)) (heq R hR) (measurableSet_cubeSet R)
  have hsplit := integral_biUnion_finset (descendantsAtDepth Q j)
    (fun R _ => measurableSet_cubeSet R) (pairwiseDisjoint_descendantsAtDepth Q j) hgR
  change (∫ x in ⋃ R ∈ (descendantsAtDepth Q j : Set (Homogenization.TriadicCube d)), cubeSet R,
      g x • HilbertVec.ofVec (w x) ∂volume) = _ at hsplit
  rw [← cubeSet_eq_iUnion_descendantsAtDepth] at hsplit
  rw [blockPairing_eq_volume_inv_smul, hsplit, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  rw [setIntegral_congr_fun (measurableSet_cubeSet R) (heq R hR).symm, integral_smul,
    block_average_hilbert R w (hwR R hR), smul_comm (c R)]
  have hratio : (cubeVolume Q)⁻¹ * cubeVolume R = ((descendantsAtDepth Q j).card : ℝ)⁻¹ := by
    rw [cubeVolume_eq_card_mul_cubeVolume_of_mem_descendantsAtDepth hR, mul_inv_rev,
      mul_right_comm, inv_mul_cancel₀ (cubeVolume_pos R).ne', one_mul]
  rw [smul_smul, hratio]

private theorem block_descendantsAverage_norm_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    (j : ℕ) (w : Vec d → Vec d) :
    descendantsAverage Q j (fun R => ‖HilbertVec.ofVec (cubeAverageVec R w)‖) ≤
      Real.sqrt (blockTileMeanSq Q w j) := by
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have h := descendantsAverage_mul_le_Lp_mul_Lq_of_nonneg Q j
    (fun R => ‖HilbertVec.ofVec (cubeAverageVec R w)‖) (fun _ => 1) hpq
    (fun _ _ => norm_nonneg _) (fun _ _ => zero_le_one)
  simpa only [mul_one, Real.rpow_two, blockTileMeanSq, one_pow, Real.one_rpow, descendantsAverage_const,
    one_div, invOf_eq_inv, Real.sqrt_eq_rpow] using h

/-- Cauchy--Schwarz on the small cube's tiles. -/
theorem blockPairing_norm_le_tileRMS {d : ℕ} (Q : Homogenization.TriadicCube d)
    (j : ℕ) (g : Vec d → ℝ) (w : Vec d → Vec d)
    (hw : IntegrableOn (fun x => HilbertVec.ofVec (w x)) (cubeSet Q) volume)
    (c : Homogenization.TriadicCube d → ℝ)
    (hc : ∀ R ∈ descendantsAtDepth Q j, Set.EqOn g (fun _ => c R) (cubeSet R))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ R ∈ descendantsAtDepth Q j, |c R| ≤ M) :
    ‖blockPairing Q g w‖ ≤ M * Real.sqrt (blockTileMeanSq Q w j) := by
  rw [blockPairing_eq_tileSum Q j g w hw c hc, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((descendantsAtDepth Q j).card : ℝ)⁻¹ *
        ∑ R ∈ descendantsAtDepth Q j, M * ‖HilbertVec.ofVec (cubeAverageVec R w)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun R hR => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbound R hR) (norm_nonneg _)
    _ = M * descendantsAverage Q j (fun R => ‖HilbertVec.ofVec (cubeAverageVec R w)‖) := by
      simp only [descendantsAverage, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (block_descendantsAverage_norm_le Q j w) hM

/-- Each depth-`j` tile of a subcube at depth `m` appears at parent depth
`m + j`. The squared RMS loses exactly the inverse fraction of tiles. -/
theorem blockTileMeanSq_le_parent {d : ℕ} {P Q : Homogenization.TriadicCube d}
    {m : ℕ} (hQ : Q ∈ descendantsAtDepth P m) (j : ℕ) (w : Vec d → Vec d) :
    blockTileMeanSq Q w j ≤ (3 : ℝ) ^ (d * m) * blockTileMeanSq P w (m + j) := by
  let D := descendantsAtDepth Q j
  let E := descendantsAtDepth P (m + j)
  have hDE : D ⊆ E := fun _ hR => mem_descendantsAtDepth_add hQ hR
  have hs : ∑ R ∈ D, ‖HilbertVec.ofVec (cubeAverageVec R w)‖ ^ 2 ≤
      ∑ R ∈ E, ‖HilbertVec.ofVec (cubeAverageVec R w)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hDE (fun _ _ _ => sq_nonneg _)
  have hcard : (E.card : ℝ) = (3 : ℝ) ^ (d * m) * (D.card : ℝ) := by
    dsimp [D, E]
    simp only [descendantsAtDepth_card, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul, Nat.cast_mul]
  have hpos : (D.card : ℝ) ≠ 0 := by
    exact_mod_cast (descendantsAtDepth_nonempty Q j).card_ne_zero
  have hratio : (3 : ℝ) ^ (d * m) * (E.card : ℝ)⁻¹ = (D.card : ℝ)⁻¹ := by
    rw [hcard]
    field_simp
  unfold blockTileMeanSq descendantsAverage
  change (D.card : ℝ)⁻¹ * _ ≤ (3 : ℝ) ^ (d * m) * ((E.card : ℝ)⁻¹ * _)
  rw [← mul_assoc, hratio]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end SpontaneousStochasticity.BlockDuality
