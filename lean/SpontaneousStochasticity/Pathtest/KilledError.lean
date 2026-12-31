module

public import SpontaneousStochasticity.Pathtest.Tests
import MarkovProcess.Path.ExitTime
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Error from killing a discounted path test -/

public section

namespace SpontaneousStochasticity.Pathtest

open Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d k : ℕ}

private theorem pathTest_killed_restrict (U : Set (Vec d)) (lam : Fin k → ℝ)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    killedPathTest U lam (fun i ↦ (f i).compContinuous ⟨Subtype.val, continuous_subtype_val⟩) w =
    ∫ s in Ici 0, {s | ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime U w}.indicator
      (fun s ↦ pathTestWeight lam s * pathTestProduct f w s) s := by
  classical
  unfold killedPathTest
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
  by_cases h : ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime U w
  · rw [indicator_of_mem (show s ∈ {s | ENNReal.ofReal (∑ i, s i) <
      ContinuousPath.exitTime U w} from h), ite_eq_left h]
    congr 1
    unfold pathTestProduct
    exact Finset.prod_congr rfl fun i _ ↦ dite_eq_left (pathTest_observation_mem w s hs h i)
  · rw [indicator_of_notMem (show s ∉ {s | ENNReal.ofReal (∑ i, s i) <
      ContinuousPath.exitTime U w} from h), ite_eq_right h]

/-- Restricting whole-space data to the whole state space leaves the test unchanged. -/
theorem killedPathTest_univ (lam : Fin k → ℝ) (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) :
    killedPathTest univ lam (fun i ↦ (f i).compContinuous ⟨Subtype.val, continuous_subtype_val⟩) w =
      pathTest lam f w := by
  rw [pathTest_killed_restrict, pathTest]
  have h : ContinuousPath.exitTime univ w = ⊤ :=
    (ContinuousPath.exitTime_eq_top_iff _ _).mpr fun _ ↦ mem_univ _
  simp [h]

private theorem pathTest_pointwise_killed_error (U : Set (Vec d)) (lam : Fin k → ℝ)
    (hlam : ∀ i, 0 < lam i) (f : Fin k → Vec d →ᵇ ℝ) (t : ℝ)
    (w : ContinuousPath (Vec d)) :
    ‖pathTest lam f w -
      killedPathTest U lam (fun i ↦ (f i).compContinuous ⟨Subtype.val, continuous_subtype_val⟩) w‖ ≤
    (∏ i, ‖f i‖ / lam i) *
      ({w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal t}.indicator (fun _ ↦ (1 : ℝ)) w +
      ∫ s : Fin k → ℝ in Ici 0, {s | t < ∑ i, s i}.indicator
        (fun s ↦ ∏ i, lam i * Real.exp (-lam i * s i)) s) := by
  classical
  let μ : Measure (Fin k → ℝ) := volume.restrict (Ici 0)
  let W := pathTestWeight lam
  let G := fun s ↦ W s * pathTestProduct f w s
  let M := ∏ i, ‖f i‖
  let D := ∏ i, lam i
  let S := {s : Fin k → ℝ | ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime U w}
  let T := {s : Fin k → ℝ | t < ∑ i, s i}
  let a := {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal t}.indicator (fun _ ↦ (1 : ℝ)) w
  have hsum : Continuous (fun s : Fin k → ℝ ↦ ∑ i, s i) := by fun_prop
  have hS : MeasurableSet S := measurableSet_lt
    (ENNReal.measurable_ofReal.comp hsum.measurable) measurable_const
  have hT : MeasurableSet T := measurableSet_lt measurable_const hsum.measurable
  have hW : Integrable W μ := integrableOn_pathTestWeight lam hlam
  have hnorm (s : Fin k → ℝ) : ‖G s‖ ≤ M * W s := by
    have hpos : 0 ≤ W s := (Real.exp_pos _).le
    rw [show G s = W s * pathTestProduct f w s from rfl, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg hpos, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_pathTestProduct_le f w s) hpos
  have hG : Integrable G μ :=
    (hW.const_mul M).mono'
      (((continuous_pathTestWeight lam).mul
        ((continuous_pathTestProduct f).comp (continuous_const.prodMk continuous_id))
        ).aestronglyMeasurable) (Filter.Eventually.of_forall hnorm)
  have ha : 0 ≤ a := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hb (s : Fin k → ℝ) :
      ‖G s - S.indicator G s‖ ≤ (M * a) * W s + M * T.indicator W s := by
    have hWpos : 0 ≤ W s := (Real.exp_pos _).le
    have hM : 0 ≤ M := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    by_cases hs : s ∈ S
    · rw [indicator_of_mem hs, sub_self, norm_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg hM ha) hWpos)
        (mul_nonneg hM (indicator_nonneg (fun x _ ↦ (Real.exp_pos _).le) s))
    · rw [indicator_of_notMem hs, sub_zero]
      refine (hnorm s).trans ?_
      by_cases ht : s ∈ T
      · rw [indicator_of_mem ht]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hM ha) hWpos)
      · have he : ContinuousPath.exitTime U w ≤ ENNReal.ofReal t :=
          (le_of_not_gt hs).trans (ENNReal.ofReal_le_ofReal (le_of_not_gt ht))
        have ha' : a = 1 := indicator_of_mem (s := {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal t}) he _
        rw [ha', mul_one, indicator_of_notMem ht, mul_zero, add_zero]
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ hlam i
  have hmass : ∫ s, W s ∂μ = D⁻¹ := by
    rw [integral_pathTestWeight lam hlam, Finset.prod_inv_distrib]
  have hfactor : (∏ i, ‖f i‖ / lam i) = M / D := Finset.prod_div_distrib _ _
  have hdensity (s : Fin k → ℝ) : (∏ i, lam i * Real.exp (-lam i * s i)) = D * W s := by
    simp only [D, W, pathTestWeight, Finset.prod_mul_distrib, ← Real.exp_sum,
      neg_mul, Finset.sum_neg_distrib]
  have htail :
      (∫ s, T.indicator (fun s ↦ ∏ i, lam i * Real.exp (-lam i * s i)) s ∂μ) =
        D * ∫ s, T.indicator W s ∂μ := by
    simp_rw [hdensity, integral_indicator hT, integral_const_mul]
  rw [pathTest_killed_restrict, pathTest]
  change ‖(∫ s, G s ∂μ) - ∫ s, S.indicator G s ∂μ‖ ≤ _
  rw [← integral_sub hG (hG.indicator hS)]
  calc
    _ ≤ ∫ s, (M * a) * W s + M * T.indicator W s ∂μ :=
      norm_integral_le_of_norm_le ((hW.const_mul _).add ((hW.indicator hT).const_mul _))
        (Filter.Eventually.of_forall hb)
    _ = _ := by
      change _ = (∏ i, ‖f i‖ / lam i) *
        (a + ∫ s, T.indicator (fun s ↦ ∏ i, lam i * Real.exp (-lam i * s i)) s ∂μ)
      rw [integral_add (hW.const_mul _) ((hW.indicator hT).const_mul _),
        integral_const_mul, integral_const_mul, hmass, hfactor, htail]
      field_simp [hD.ne']

/-- The expected killed-test error is bounded by the exit probability by time
`t` plus the tail of the sum of independent discount times, with the same
product of scaled sup norms in both terms. -/
theorem pathTest_killed_error (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i)
    (f : Fin k → Vec d →ᵇ ℝ) (Q : PathLaw d) (U : Set (Vec d)) (hU : IsOpen U)
    (t : ℝ) (_ht : 0 < t) :
    |∫ w, (pathTest lam f w -
      killedPathTest U lam (fun i ↦ (f i).compContinuous ⟨Subtype.val, continuous_subtype_val⟩) w)
      ∂Q.toMeasure| ≤
    (∏ i, ‖f i‖ / lam i) *
      (Q.toMeasure.real {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal t} +
      ∫ s : Fin k → ℝ in Ici 0, {s | t < ∑ i, s i}.indicator
        (fun s ↦ ∏ i, lam i * Real.exp (-lam i * s i)) s) := by
  let E := {w : ContinuousPath (Vec d) | ContinuousPath.exitTime U w ≤ ENNReal.ofReal t}
  let A := ∏ i, ‖f i‖ / lam i
  let B := ∫ s : Fin k → ℝ in Ici 0, {s | t < ∑ i, s i}.indicator
    (fun s ↦ ∏ i, lam i * Real.exp (-lam i * s i)) s
  have hE : MeasurableSet E :=
    ContinuousPath.canonicalFiltration.le _ _
      (ContinuousPath.isStoppingTime_exitTime U hU (Real.toNNReal t))
  have hi : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) Q.toMeasure :=
    (integrable_const _).indicator hE
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ w, A * (E.indicator (fun _ ↦ (1 : ℝ)) w + B) ∂Q.toMeasure :=
      norm_integral_le_of_norm_le ((hi.add (integrable_const B)).const_mul A)
        (Filter.Eventually.of_forall (pathTest_pointwise_killed_error U lam hlam f t))
    _ = _ := by
      rw [integral_const_mul, integral_add hi (integrable_const B),
        integral_indicator hE, setIntegral_const]
      simp [E, A, B, smul_eq_mul]

end SpontaneousStochasticity.Pathtest
