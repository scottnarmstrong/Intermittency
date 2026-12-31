module

public import IntermittentField.Variance.Main.Fine
import IntermittentField.Variance.Main.Basic
import IntermittentField.Genealogy.Descent.Algebra
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The conditional expectation `θ_I` of the child average (`06-genealogy.tex:176`)

`θ_I(a) = E[⨍_Q w_Q ψ(𝔹_{V_I,Q}(Id + a))]` is measurable, bounded by `sup |ψ|`, and Lipschitz for the
operator norm with constant `L_ψ E ⨍_Q |𝔹_{V_I,Q}|`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- A function Lipschitz for the operator norm is measurable. -/
theorem crvar2_measurable_of_lipschitz {ψ : Mat d → ℝ} {L : ℝ}
    (hL : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B)) : Measurable ψ := by
  refine Continuous.measurable (continuous_iff_continuousAt.2 fun A ↦ ?_)
  have hg : Continuous fun B : Mat d ↦ Real.sqrt (L ^ 2 * matInner (B - A) (B - A)) :=
    Real.continuous_sqrt.comp (continuous_const.mul
      (gndesc_continuous_matInner_self.comp (continuous_id.sub continuous_const)))
  have h0 : Filter.Tendsto (fun B : Mat d ↦ Real.sqrt (L ^ 2 * matInner (B - A) (B - A)))
      (nhds A) (nhds 0) := by
    have h00 : matInner (0 : Mat d) 0 = 0 := by simp [matInner]
    simpa [h00] using hg.tendsto A
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun B ↦ dist_nonneg) (fun B ↦ ?_) h0
  rw [Real.dist_eq]
  exact Real.abs_le_sqrt (crvar2_sq_sub_le hL B A)

/-- The conditional expectation of the child average given the fresh matrix `a`. -/
@[expose] noncomputable def crvar2Theta (M : ABKModel d) [NeZero d] (n k : ℤ)
    (w : (Fin d → ℤ) → ℝ) (ψ : Mat d → ℝ) (I : Fin d → ℤ) (a : Mat d) : ℝ :=
  ∫ ω, crvar2Avg n k w ψ I (crvar2Cell M n k I ω) a ∂M.P.toMeasure

theorem crvar2Theta_eq_map (M : ABKModel d) [NeZero d] {n k : ℤ} (hnk : n ≤ k)
    (w : (Fin d → ℤ) → ℝ) {ψ : Mat d → ℝ} (hψ : Measurable ψ) (I : Fin d → ℤ) (a : Mat d) :
    crvar2Theta M n k w ψ I a =
      ∫ u, crvar2Avg n k w ψ I u a ∂(M.P.toMeasure.map (crvar2Cell M n k I)) := by
  have hm : Measurable fun u : cellIndex d n k → Mat d ↦ crvar2Avg n k w ψ I u a :=
    (crvar2_measurable_avg (n := n) (k := k) w hψ I).comp (measurable_id.prodMk measurable_const)
  rw [integral_map (crvar2_aemeasurable_cell M hnk I) hm.aestronglyMeasurable]
  rfl

theorem crvar2Theta_measurable (M : ABKModel d) [NeZero d] {n k : ℤ} (hnk : n ≤ k)
    (w : (Fin d → ℤ) → ℝ) {ψ : Mat d → ℝ} (hψ : Measurable ψ) (I : Fin d → ℤ) :
    Measurable (crvar2Theta M n k w ψ I) := by
  have : IsProbabilityMeasure (M.P.toMeasure.map (crvar2Cell M n k I)) :=
    (Measure.isProbabilityMeasure_map_iff (crvar2_aemeasurable_cell M hnk I)).2 inferInstance
  rw [show crvar2Theta M n k w ψ I = fun a ↦ ∫ u, crvar2Avg n k w ψ I u a
    ∂(M.P.toMeasure.map (crvar2Cell M n k I)) from funext (crvar2Theta_eq_map M hnk w hψ I)]
  exact ((crvar2_measurable_avg (n := n) (k := k) w hψ I).stronglyMeasurable.integral_prod_left
    (μ := M.P.toMeasure.map (crvar2Cell M n k I))).measurable

theorem crvar2Theta_abs_le (M : ABKModel d) [NeZero d] {n k : ℤ} {w : (Fin d → ℤ) → ℝ}
    (hw : ∀ y, |w y| ≤ 1) {ψ : Mat d → ℝ} {S : ℝ} (hS : ∀ A, |ψ A| ≤ S) (I : Fin d → ℤ)
    (a : Mat d) : |crvar2Theta M n k w ψ I a| ≤ S := by
  have := norm_integral_le_of_norm_le_const (μ := M.P.toMeasure)
    (f := fun ω ↦ crvar2Avg n k w ψ I (crvar2Cell M n k I ω) a) (C := S)
    (.of_forall fun ω ↦ by simpa using crvar2_abs_avg_le hw hS I _ a)
  simpa [crvar2Theta] using this

/-- The child average is Lipschitz in `a`, with constant the cell average of `‖𝔹‖`. -/
theorem crvar2_avg_sub_le {n k : ℤ} {w : (Fin d → ℤ) → ℝ} (hw : ∀ y, |w y| ≤ 1)
    {ψ : Mat d → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B))
    (I : Fin d → ℤ) (u : cellIndex d n k → Mat d) (a a' : Mat d) :
    |crvar2Avg n k w ψ I u a - crvar2Avg n k w ψ I u a'| ≤
      L * matrixOperatorNorm (a - a') * cellAvg (cellIndex d n k) fun r ↦ matrixOperatorNorm (u r) := by
  have := (finite_cellIndex d n k).to_subtype
  have := Fintype.ofFinite (cellIndex d n k)
  have hc : (0 : ℝ) ≤ (Fintype.card (cellIndex d n k) : ℝ)⁻¹ := by positivity
  unfold crvar2Avg
  simp only [crvar2_cellAvg_eq]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc]
  have hr (r : cellIndex d n k) : |w (crvar2Fine n k I r) * ψ (u r * (1 + a)) -
      w (crvar2Fine n k I r) * ψ (u r * (1 + a'))| ≤ L * matrixOperatorNorm (a - a') *
        matrixOperatorNorm (u r) := by
    rw [← mul_sub, abs_mul]
    have h1 : matrixOperatorNorm (u r * (1 + a) - u r * (1 + a')) ≤
        matrixOperatorNorm (u r) * matrixOperatorNorm (a - a') := by
      rw [← Matrix.mul_sub, add_sub_add_left_eq_sub]
      exact matrixOperatorNorm_mul_le _ _
    calc |w (crvar2Fine n k I r)| * |ψ (u r * (1 + a)) - ψ (u r * (1 + a'))|
        ≤ 1 * (L * matrixOperatorNorm (u r * (1 + a) - u r * (1 + a'))) :=
          mul_le_mul (hw _) (hL _ _) (abs_nonneg _) zero_le_one
      _ ≤ L * matrixOperatorNorm (a - a') * matrixOperatorNorm (u r) := by
          rw [one_mul]
          nlinarith [mul_le_mul_of_nonneg_left h1 hL0]
  calc (Fintype.card (cellIndex d n k) : ℝ)⁻¹ * |∑ r, _| ≤
        (Fintype.card (cellIndex d n k) : ℝ)⁻¹ * ∑ r, L * matrixOperatorNorm (a - a') *
          matrixOperatorNorm (u r) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ ↦ hr r)) hc
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `θ_I` is Lipschitz for the operator norm, with constant `L` times the mean of `E ⨍_Q ‖𝔹_{V_I,Q}‖`. -/
theorem crvar2Theta_lipschitz (M : ABKModel d) [NeZero d] {n k : ℤ} (hnk : n ≤ k)
    {w : (Fin d → ℤ) → ℝ} (hw : ∀ y, |w y| ≤ 1) {ψ : Mat d → ℝ} (hψ : Measurable ψ) {S L C : ℝ}
    (hS : ∀ A, |ψ A| ≤ S) (hL0 : 0 ≤ L) (hL : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B))
    (I : Fin d → ℤ)
    (hN : Integrable (fun ω ↦ cellAvg (cellIndex d n k) fun r ↦
      matrixOperatorNorm (crvar2Cell M n k I ω r)) M.P.toMeasure)
    (hC : ∫ ω, cellAvg (cellIndex d n k) (fun r ↦ matrixOperatorNorm (crvar2Cell M n k I ω r))
      ∂M.P.toMeasure ≤ C) (a a' : Mat d) :
    |crvar2Theta M n k w ψ I a - crvar2Theta M n k w ψ I a'| ≤ L * C * matrixOperatorNorm (a - a') := by
  have hi (b : Mat d) : Integrable (fun ω ↦ crvar2Avg n k w ψ I (crvar2Cell M n k I ω) b)
      M.P.toMeasure :=
    Integrable.of_bound (crvar2_aemeasurable_avg M hnk w hψ I aemeasurable_const).aestronglyMeasurable S
      (.of_forall fun ω ↦ by simpa using crvar2_abs_avg_le hw hS I _ b)
  unfold crvar2Theta
  rw [← integral_sub (hi a) (hi a')]
  have h0 : 0 ≤ L * matrixOperatorNorm (a - a') := mul_nonneg hL0 (matrixOperatorNorm_nonneg _)
  calc |∫ ω, (crvar2Avg n k w ψ I (crvar2Cell M n k I ω) a -
        crvar2Avg n k w ψ I (crvar2Cell M n k I ω) a') ∂M.P.toMeasure|
      ≤ ∫ ω, L * matrixOperatorNorm (a - a') * cellAvg (cellIndex d n k) (fun r ↦
          matrixOperatorNorm (crvar2Cell M n k I ω r)) ∂M.P.toMeasure :=
        (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_of_norm_le (hN.const_mul _)
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact crvar2_avg_sub_le hw hL0 hL I _ a a'))
    _ = L * matrixOperatorNorm (a - a') * ∫ ω, cellAvg (cellIndex d n k) (fun r ↦
          matrixOperatorNorm (crvar2Cell M n k I ω r)) ∂M.P.toMeasure := integral_const_mul _ _
    _ ≤ L * matrixOperatorNorm (a - a') * C := mul_le_mul_of_nonneg_left hC h0
    _ = _ := by ring

end IntermittentField
