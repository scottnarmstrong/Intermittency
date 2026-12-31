module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.Tree.Minkowski
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# Conditional moments of finite sums over the children

Conditional Minkowski and linearity for the finite combinations of
conditional moments in AZ, `sections/08-weighted.tex:608–620`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω ι : Type*} {m g : MeasurableSpace Ω}
  {μ : @Measure Ω m} [IsFiniteMeasure μ]

/-- If a positive variable is dominated by a sum of roots of moment densities,
its conditional moment root is bounded by the sum of their conditional moment roots. -/
theorem tree_condLExp_rpow_le_of_le_sum_of_one_le {p : ℝ} (hp : 1 ≤ p) (hg : g ≤ m)
    (s : Finset ι) {L : Ω → ℝ≥0∞} {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ i ∈ s, AEMeasurable (F i) μ)
    (hL : ∀ᵐ ω ∂μ, L ω ^ (1 / p) ≤ ∑ i ∈ s, F i ω ^ (1 / p)) :
    ∀ᵐ ω ∂μ, μ⁻[L | g] ω ^ (1 / p) ≤ ∑ i ∈ s, μ⁻[F i | g] ω ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpi : 0 < 1 / p := one_div_pos.mpr hp0
  have cancel (x : ℝ≥0∞) : (x ^ (1 / p)) ^ p = x := by
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have hdom := condLExp_mono (mΩ := g) (P := μ)
    (hL.mono fun ω h ↦ (cancel (L ω)) ▸ ENNReal.rpow_le_rpow h hp0.le)
  refine (hdom.and ?_).mono fun ω ⟨hl, hs⟩ ↦ (ENNReal.rpow_le_rpow hl hpi.le).trans hs
  clear hdom hL L
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0]
      change ∀ᵐ ω ∂μ, μ⁻[0 | g] ω ^ (1 / p) ≤ 0
      rw [condLExp_zero]
      exact ae_of_all _ fun _ ↦ (ENNReal.zero_rpow_of_pos hpi).le
  | @insert i s hi ih =>
      have hiF := hF i (Finset.mem_insert_self _ _)
      have hsF j hj := hF j (Finset.mem_insert_of_mem hj)
      have hsum : AEMeasurable (fun ω ↦ ∑ j ∈ s, F j ω ^ (1 / p)) μ :=
        Finset.aemeasurable_fun_sum _ fun j hj ↦ (hsF j hj).pow_const _
      simp only [Finset.sum_insert hi]
      have hadd := tree_condLExp_rpow_add_le_of_one_le hg hp (hiF.pow_const (1 / p)) hsum
      filter_upwards [hadd, ih hsF] with ω ht hs
      simp only [cancel] at ht
      exact ht.trans (add_le_add_right hs _)

/-- If a positive variable is dominated by a sum of roots of moment densities,
its conditional moment root is bounded by the sum of their conditional moment roots. -/
theorem tree_condLExp_rpow_le_of_le_sum {p : ℝ} (hp : 1 < p) (hg : g ≤ m)
    (s : Finset ι) {L : Ω → ℝ≥0∞} {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ i ∈ s, AEMeasurable (F i) μ)
    (hL : ∀ᵐ ω ∂μ, L ω ^ (1 / p) ≤ ∑ i ∈ s, F i ω ^ (1 / p)) :
    ∀ᵐ ω ∂μ, μ⁻[L | g] ω ^ (1 / p) ≤ ∑ i ∈ s, μ⁻[F i | g] ω ^ (1 / p) :=
  tree_condLExp_rpow_le_of_le_sum_of_one_le hp.le hg s hF hL

omit [IsFiniteMeasure μ] in
/-- Conditioning the average of a finite family is the average of the conditional expectations. -/
theorem tree_condLExp_average (s : Finset ι) {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ i ∈ s, AEMeasurable (F i) μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ (∑ i ∈ s, F i η) / s.card | g] ω =
      (∑ i ∈ s, μ⁻[F i | g] ω) / s.card := by
  classical
  let G (i : ι) : Ω → ℝ≥0∞ := if i ∈ s then F i else fun _ ↦ 0
  have hG i : AEMeasurable (G i) μ := by
    by_cases h : i ∈ s
    · simpa only [G, ite_eq_left h] using hF i h
    · simpa only [G, ite_eq_right h] using (aemeasurable_const (μ := μ) (b := (0 : ℝ≥0∞)))
  have he : (∑ i ∈ s, G i) = ∑ i ∈ s, F i :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
  have H := condLExp_smul (mΩ := g) (P := μ) (∑ i ∈ s, F i)
    (Finset.aemeasurable_sum _ hF) (s.card : ℝ≥0∞)⁻¹
  filter_upwards [condLExp_finsetSum (P := μ) g s hG, H] with ω hs hh
  have hcs : ∑ i ∈ s, μ⁻[G i | g] ω = ∑ i ∈ s, μ⁻[F i | g] ω :=
    Finset.sum_congr rfl fun i hi ↦ by rw [show G i = F i from ite_eq_left hi]
  change μ⁻[fun η ↦ (s.card : ℝ≥0∞)⁻¹ * (∑ i ∈ s, F i) η | g] ω =
    (s.card : ℝ≥0∞)⁻¹ * μ⁻[∑ i ∈ s, F i | g] ω at hh
  rw [he, Finset.sum_apply, hcs] at hs
  simpa only [div_eq_mul_inv, mul_comm, Finset.sum_apply, hs] using hh

/-- A nonnegative coefficient measurable for the conditioning algebra factors out
of the conditional moment root. -/
theorem tree_condLExp_rpow_mul {p : ℝ} (hp : 0 < p) (hg : g ≤ m)
    {c F : Ω → ℝ≥0∞} (hc : Measurable[g] c) (hF : AEMeasurable F μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ c η ^ p * F η | g] ω ^ (1 / p) =
      c ω * μ⁻[F | g] ω ^ (1 / p) := by
  filter_upwards [wtCondLExp_mul_of_measurable hg (hc.pow_const p) hF] with ω h
  rw [h, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, one_div,
    ENNReal.rpow_rpow_inv hp.ne']

end AnomalousScaling.Weighted
