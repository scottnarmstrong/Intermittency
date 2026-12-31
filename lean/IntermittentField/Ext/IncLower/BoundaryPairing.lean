module

public import IntermittentField.Ext.IncLower.Layer
import IntermittentField.Ext.IncLower.Cancellation

/-!
# The boundary pairing estimate

The finite cancellation estimate is used only on the descendants that reach the
boundary layer. Hölder's inequality supplies the fractional power of the relative
layer size, uniformly in the moment order.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

private theorem incLower_layer_average_le [NeZero d] (Q : TriadicCube d) {j : ℕ} (hj : 2 ≤ j) (s : ℕ)
    (F : Vec d → ℝ) {p : ℝ} (hp : 1 < p) :
    descendantsAverage Q j (fun T ↦
      if T ∈ incLowerLayer Q j then descendantsAverage T s (fun R ↦ |cubeAverage R F|) else 0) ≤
      (8 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) *
        (descendantsAverage Q (j + s) (fun R ↦ |cubeAverage R F| ^ p)) ^ (1 / p) := by
  classical
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 0 < q := hpq.symm.pos
  have hqp : 1 / q = 1 - 1 / p := by linarith only [hpq.one_div_add_one_div]
  let I := fun T : TriadicCube d ↦ if T ∈ incLowerLayer Q j then (1 : ℝ) else 0
  let A := fun T : TriadicCube d ↦ descendantsAverage T s (fun R ↦ |cubeAverage R F|)
  let P := fun T : TriadicCube d ↦ descendantsAverage T s (fun R ↦ |cubeAverage R F| ^ p)
  have hI (T : TriadicCube d) : 0 ≤ I T := by dsimp [I]; split <;> norm_num
  have hA (T : TriadicCube d) : 0 ≤ A T :=
    descendantsAverage_nonneg _ _ _ fun _ _ ↦ abs_nonneg _
  have hP (T : TriadicCube d) : 0 ≤ P T :=
    descendantsAverage_nonneg _ _ _ fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hAp (T : TriadicCube d) : A T ^ p ≤ P T := by
    have hc := descendantsAverage_mul_le_Lp_mul_Lq_of_nonneg T s
      (fun R ↦ |cubeAverage R F|) (fun _ ↦ 1) hpq
      (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ zero_le_one)
    simp only [mul_one, Real.one_rpow, descendantsAverage_const_eq] at hc
    change A T ≤ P T ^ (1 / p) at hc
    calc
      _ ≤ (P T ^ (1 / p)) ^ p := Real.rpow_le_rpow (hA T) hc hpq.pos.le
      _ = _ := by rw [← Real.rpow_mul (hP T), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hselect : descendantsAverage Q j (fun T ↦ I T ^ q) =
      ((incLowerLayer Q j).card : ℝ) / (descendantsAtDepth Q j).card := by
    have hfilter : ((descendantsAtDepth Q j).filter (fun T ↦ T ∈ incLowerLayer Q j)) =
        incLowerLayer Q j := by
      ext T
      exact ⟨fun h ↦ (Finset.mem_filter.1 h).2,
        fun h ↦ Finset.mem_filter.2 ⟨(mem_incLowerLayer.1 h).1, h⟩⟩
    unfold descendantsAverage
    have hpow (T : TriadicCube d) : I T ^ q = if T ∈ incLowerLayer Q j then 1 else 0 := by
      by_cases hT : T ∈ incLowerLayer Q j <;> simp [I, hT, Real.zero_rpow hq.ne']
    simp_rw [hpow]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
  have hsize :
      (descendantsAverage Q j (fun T ↦ I T ^ q)) ^ (1 / q) ≤
        (8 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) := by
    rw [hselect, hqp]
    have ht₀ : 0 ≤ 1 - 1 / p := by rw [← hqp]; positivity
    have ht₁ : 1 - 1 / p ≤ 1 := by linarith only [show 0 ≤ 1 / p by positivity]
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have h8d : 1 ≤ (8 * d : ℝ) := by linarith only [hd]
    refine (Real.rpow_le_rpow (by positivity) (incLowerLayer_card Q hj) ht₀).trans ?_
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h8d ht₁
  have hholder := descendantsAverage_mul_le_Lp_mul_Lq_of_nonneg Q j A I hpq
    (fun T _ ↦ hA T) (fun T _ ↦ hI T)
  have hnorm :
      (descendantsAverage Q j (fun T ↦ A T ^ p)) ^ (1 / p) ≤
        (descendantsAverage Q (j + s) (fun R ↦ |cubeAverage R F| ^ p)) ^ (1 / p) := by
    rw [descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
    exact Real.rpow_le_rpow (descendantsAverage_nonneg _ _ _ fun T _ ↦ Real.rpow_nonneg (hA T) _)
      (descendantsAverage_le_descendantsAverage _ _ fun T _ ↦ hAp T) (div_nonneg zero_le_one hpq.pos.le)
  have he (T : TriadicCube d) :
      (if T ∈ incLowerLayer Q j then A T else 0) = A T * I T := by
    by_cases hT : T ∈ incLowerLayer Q j <;> simp [I, hT]
  simp_rw [← show ∀ T, A T = descendantsAverage T s (fun R ↦ |cubeAverage R F|) from fun _ ↦ rfl, he]
  exact hholder.trans ((mul_le_mul hnorm hsize
    (by exact Real.rpow_nonneg (descendantsAverage_nonneg _ _ _ fun T _ ↦ Real.rpow_nonneg (hI T) _) _)
    (Real.rpow_nonneg (descendantsAverage_nonneg _ _ _ fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).trans_eq
    (mul_comm _ _))

/-- The pairing with a test supported in the outer three layers, up to a finite-scale remainder.
The test's Lipschitz bound is the inverse side of a cell at the first retained depth. -/
theorem incLower_boundary_pairing_le [NeZero d] (Q : TriadicCube d) {j : ℕ} (hj : 2 ≤ j)
    (w F : Vec d → ℝ) (hw₁ : ∀ x, |w x| ≤ 1)
    (hwzero : ∀ x, ‖x - cubeCenter Q‖ ≤ cubeRadius Q - 3 * (cubeScaleFactor Q / 3 ^ j) → w x = 0)
    (hw : LipschitzWith ⟨(cubeScaleFactor Q / 3 ^ j)⁻¹, by unfold cubeScaleFactor; positivity⟩ w)
    (hF : Continuous F) {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ x ∈ openCubeSet Q, |F x| ≤ B)
    {p : ℝ} (hp : 1 < p) (J : ℕ) :
    |cubeAverage Q (fun x ↦ w x * F x)| ≤
      (32 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) *
        (∑ s ∈ Finset.range (J + 1), (1 / 3 : ℝ) ^ s *
          (descendantsAverage Q (j + s) (fun R ↦ |cubeAverage R F| ^ p)) ^ (1 / p)) +
      B / 3 ^ J := by
  classical
  let h := cubeScaleFactor Q / (3 : ℝ) ^ j
  have hh : 0 < h := by dsimp [h, cubeScaleFactor]; positivity
  let M := fun (s : ℕ) (T : TriadicCube d) ↦ descendantsAverage T s (fun R ↦ |cubeAverage R F|)
  let G := fun (s : ℕ) (T : TriadicCube d) ↦ if T ∈ incLowerLayer Q j then M s T else 0
  have hlocal (T : TriadicCube d) (hT : T ∈ descendantsAtDepth Q j) :
      |cubeAverage T (fun x ↦ w x * F x)| ≤
        4 * (∑ s ∈ Finset.range (J + 1), (1 / 3 : ℝ) ^ s * G s T) + B / 3 ^ J := by
    by_cases hTl : T ∈ incLowerLayer Q j
    · have hscale : cubeScaleFactor T = h := by
        rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth hT, zpow_sub₀ (by norm_num),
          zpow_natCast]
        rfl
      have hb := incLower_cubeAverage_pairing_le T hw hw₁ hF hB
        (fun x hx ↦ hFB x (openCubeSet_subset_of_mem_descendantsAtDepth hT hx)) J
      change _ ≤ (1 + 3 * h⁻¹ * cubeScaleFactor T) * _ + h⁻¹ * (cubeScaleFactor T / 3 ^ J) * B at hb
      rw [hscale, mul_assoc 3, inv_mul_cancel₀ hh.ne', mul_one, ← mul_div_assoc,
        inv_mul_cancel₀ hh.ne', show (1 : ℝ) + 3 = 4 by norm_num,
        show (1 : ℝ) / 3 ^ J * B = B / 3 ^ J by ring] at hb
      simpa only [G, ite_eq_left hTl, M] using hb
    · have he := not_and.mp (mt mem_incLowerLayer.2 hTl) hT
      have hzero : (fun x ↦ w x * F x) =ᶠ[ae (volume.restrict (cubeSet T))] fun _ ↦ 0 := by
        refine (ae_restrict_iff' (measurableSet_cubeSet T)).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
        have hx₀ : ‖x - cubeCenter Q‖ ≤ cubeRadius Q - 3 * h :=
          le_of_not_gt (fun hx' ↦ he ⟨x, hx, hx'⟩)
        change w x * F x = 0
        rw [hwzero x hx₀, zero_mul]
      simp only [cubeAverage, integral_congr_ae hzero, integral_zero, mul_zero, abs_zero,
        G, ite_eq_right hTl, Finset.sum_const_zero, zero_add]
      exact div_nonneg hB (by positivity)
  have hInt : IntegrableOn (fun x ↦ w x * F x) (cubeSet Q) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, AnomalousScaling.openCubeSet_eq_cube]
    exact integrableOn_cube (hw.continuous.mul hF)
  have hbound :
      |cubeAverage Q (fun x ↦ w x * F x)| ≤
        descendantsAverage Q j (fun T ↦ 4 * (∑ s ∈ Finset.range (J + 1),
          (1 / 3 : ℝ) ^ s * G s T) + B / 3 ^ J) := by
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _ hInt, descendantsAverage, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((descendantsAtDepth Q j).card : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hlocal))
      (by positivity)
  refine hbound.trans ?_
  have hlin :
      descendantsAverage Q j (fun T ↦ 4 * (∑ s ∈ Finset.range (J + 1),
        (1 / 3 : ℝ) ^ s * G s T) + B / 3 ^ J) =
        4 * (∑ s ∈ Finset.range (J + 1), (1 / 3 : ℝ) ^ s *
            descendantsAverage Q j (G s)) + B / 3 ^ J := by
    have hadd (f : TriadicCube d → ℝ) :
        descendantsAverage Q j (fun T ↦ f T + B / 3 ^ J) =
          descendantsAverage Q j f + B / 3 ^ J := by
      simp only [descendantsAverage, Finset.sum_add_distrib, mul_add]
      have hc := descendantsAverage_const_eq Q j (B / 3 ^ J)
      unfold descendantsAverage at hc
      rw [hc]
    rw [hadd, descendantsAverage_mul_left, descendantsAverage_sum]
    simp_rw [descendantsAverage_mul_left]
  rw [hlin]
  apply add_le_add_left
  have he :
      (32 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) =
        4 * ((8 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))) := by ring
  rw [he, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  convert mul_le_mul_of_nonneg_left (incLower_layer_average_le Q hj s F hp)
    (show (0 : ℝ) ≤ (1 / 3) ^ s by positivity) using 1
  ring

end

end IntermittentField
