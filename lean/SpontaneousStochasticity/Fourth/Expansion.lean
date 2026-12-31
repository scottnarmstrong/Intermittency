module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fourth-power expansion for independent centered sums -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SpontaneousStochasticity.Fourth

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_pow_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {k : ℕ} (hk : k ≤ 4) : Integrable (fun ω ↦ f ω ^ k) μ := by
  have hp : (k : ℝ≥0∞) ≤ 4 := by exact_mod_cast hk
  apply ((hf.mono_exponent hp).integrable_norm_pow').mono'
  · exact hf.aestronglyMeasurable.pow _
  · exact Filter.Eventually.of_forall fun ω ↦ by rw [norm_pow]

private theorem integral_fourth_add {f g : Ω → ℝ} (hf : MemLp f 4 μ)
    (hg : MemLp g 4 μ) (hind : IndepFun f g μ) (hf0 : ∫ ω, f ω ∂μ = 0)
    (hg0 : ∫ ω, g ω ∂μ = 0) :
    (∫ ω, (f ω + g ω) ^ 4 ∂μ) =
      (∫ ω, f ω ^ 4 ∂μ) + (∫ ω, g ω ^ 4 ∂μ) +
        6 * (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have mixed (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
      Integrable (fun ω ↦ f ω ^ a * g ω ^ b) μ ∧
        (∫ ω, f ω ^ a * g ω ^ b ∂μ) =
          (∫ ω, f ω ^ a ∂μ) * (∫ ω, g ω ^ b ∂μ) := by
    have h := hind.comp (φ := fun x ↦ x ^ a) (ψ := fun x ↦ x ^ b)
      (measurable_id.pow_const _) (measurable_id.pow_const _)
    have hfa := integrable_pow_of_memLp_four hf ha
    have hgb := integrable_pow_of_memLp_four hg hb
    exact ⟨h.integrable_mul hfa hgb,
      h.integral_fun_mul_eq_mul_integral hfa.aestronglyMeasurable hgb.aestronglyMeasurable⟩
  obtain ⟨h31, e31⟩ := mixed 3 1 (by decide) (by decide)
  obtain ⟨h22, e22⟩ := mixed 2 2 (by decide) (by decide)
  obtain ⟨h13, e13⟩ := mixed 1 3 (by decide) (by decide)
  have h4f := integrable_pow_of_memLp_four hf (k := 4) le_rfl
  have h4g := integrable_pow_of_memLp_four hg (k := 4) le_rfl
  calc
    _ = ∫ ω, (((f ω ^ 4 + g ω ^ 4) + 4 * (f ω ^ 3 * g ω ^ 1)) +
        6 * (f ω ^ 2 * g ω ^ 2)) + 4 * (f ω ^ 1 * g ω ^ 3) ∂μ := by
          congr with ω
          ring
    _ = _ := by
      have h44 : Integrable (fun ω ↦ f ω ^ 4 + g ω ^ 4) μ := h4f.add h4g
      have hA : Integrable (fun ω ↦ f ω ^ 4 + g ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1)) μ :=
        h44.add (h31.const_mul 4)
      have hB : Integrable (fun ω ↦ f ω ^ 4 + g ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1) +
          6 * (f ω ^ 2 * g ω ^ 2)) μ := hA.add (h22.const_mul 6)
      rw [integral_add hB (h13.const_mul 4), integral_add hA (h22.const_mul 6),
        integral_add h44 (h31.const_mul 4), integral_add h4f h4g]
      simp only [pow_one] at e31 e13
      simp only [integral_const_mul, e31, e22, e13, pow_one, hf0, hg0, mul_zero, zero_mul,
        add_zero]
      ring

private theorem integral_sq_add {f g : Ω → ℝ} (hf : MemLp f 4 μ)
    (hg : MemLp g 4 μ) (hind : IndepFun f g μ) (hg0 : ∫ ω, g ω ∂μ = 0) :
    (∫ ω, (f ω + g ω) ^ 2 ∂μ) = (∫ ω, f ω ^ 2 ∂μ) + (∫ ω, g ω ^ 2 ∂μ) := by
  have hf1 := hf.integrable (by norm_num)
  have hg1 := hg.integrable (by norm_num)
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ := hind.integrable_mul hf1 hg1
  have h2f := integrable_pow_of_memLp_four hf (k := 2) (by decide)
  have h2g := integrable_pow_of_memLp_four hg (k := 2) (by decide)
  calc
    _ = ∫ ω, (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) ∂μ := by
          congr with ω
          ring
    _ = _ := by
      have h22 : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) μ := h2f.add h2g
      rw [integral_add h22 (hfg.const_mul 2), integral_add h2f h2g,
        integral_const_mul, hind.integral_fun_mul_eq_mul_integral
          hf1.aestronglyMeasurable hg1.aestronglyMeasurable, hg0, mul_zero, mul_zero, add_zero]

private theorem integral_sq_sq_le_fourth {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    (∫ ω, f ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 4 ∂μ := by
  let m := ∫ ω, f ω ^ 2 ∂μ
  have h2 := integrable_pow_of_memLp_four hf (k := 2) (by decide)
  have h4 := integrable_pow_of_memLp_four hf (k := 4) le_rfl
  have hn : 0 ≤ ∫ ω, (f ω ^ 4 - (2 * m) * f ω ^ 2) + m ^ 2 ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ f ω ^ 4 - (2 * m) * f ω ^ 2 + m ^ 2
    nlinarith only [sq_nonneg (f ω ^ 2 - m)]
  have hd : Integrable (fun ω ↦ f ω ^ 4 - (2 * m) * f ω ^ 2) μ :=
    h4.sub (h2.const_mul (2 * m))
  rw [integral_add hd (integrable_const (m ^ 2)),
    integral_sub h4 (h2.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hn
  change 0 ≤ (∫ ω, f ω ^ 4 ∂μ) - (2 * m) * m + m ^ 2 at hn
  linarith only [hn]

/-- The fourth moment consists of the pure fourth powers and the paired second moments. -/
theorem iid_centered_fourth_expansion (Z : ι → Ω → ℝ) (i₀ : ι)
    (hind : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z i₀) μ μ)
    (h4 : MemLp (Z i₀) 4 μ) (hzero : ∫ ω, Z i₀ ω ∂μ = 0) (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂μ) =
      (s.card : ℝ) * (∫ ω, Z i₀ ω ^ 4 ∂μ) +
        3 * (s.card : ℝ) * ((s.card : ℝ) - 1) * (∫ ω, Z i₀ ω ^ 2 ∂μ) ^ 2 := by
  classical
  have hz i := (hid i).memLp_iff.mpr h4
  have h0 i : ∫ ω, Z i ω ∂μ = 0 := (hid i).integral_eq.trans hzero
  have hm i (k : ℕ) : (∫ ω, Z i ω ^ k ∂μ) = ∫ ω, Z i₀ ω ^ k ∂μ :=
    ((hid i).comp (measurable_id.pow_const k)).integral_eq
  have hs (t : Finset ι) : MemLp (∑ i ∈ t, Z i) 4 μ :=
    memLp_finsetSum' t fun i _ ↦ hz i
  suffices ∀ t : Finset ι,
      (∫ ω, ((∑ i ∈ t, Z i) ω) ^ 2 ∂μ) = (t.card : ℝ) * (∫ ω, Z i₀ ω ^ 2 ∂μ) ∧
      (∫ ω, ((∑ i ∈ t, Z i) ω) ^ 4 ∂μ) =
        (t.card : ℝ) * (∫ ω, Z i₀ ω ^ 4 ∂μ) +
          3 * (t.card : ℝ) * ((t.card : ℝ) - 1) * (∫ ω, Z i₀ ω ^ 2 ∂μ) ^ 2 by
    simpa only [Finset.sum_apply] using (this s).2
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hInd := (hind.indepFun_finsetSum_of_notMem₀
      (fun j ↦ (hz j).aemeasurable) hi).symm
    have ht0 : ∫ ω, (∑ j ∈ t, Z j) ω ∂μ = 0 := by
      rw [show (∫ ω, (∑ j ∈ t, Z j) ω ∂μ) = ∫ ω, ∑ j ∈ t, Z j ω ∂μ by
        simp only [Finset.sum_apply], integral_finsetSum t (fun j _ ↦ (hz j).integrable (by norm_num))]
      simp only [h0, Finset.sum_const_zero]
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    constructor
    · simp only [Pi.add_apply, integral_sq_add (hz i) (hs t) hInd ht0, hm, ih.1]
      ring
    · simp only [Pi.add_apply, integral_fourth_add (hz i) (hs t) hInd (h0 i) ht0, hm, ih.1,
        ih.2]
      ring

/-- Fourth-power bound before taking the fourth root, with the full cell count. -/
theorem iid_centered_fourth_sum_le (Z : ι → Ω → ℝ) (i₀ : ι)
    (hind : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z i₀) μ μ)
    (h4 : MemLp (Z i₀) 4 μ) (hzero : ∫ ω, Z i₀ ω ∂μ = 0) (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂μ) ≤
      3 * (s.card : ℝ) ^ 2 * (∫ ω, Z i₀ ω ^ 4 ∂μ) := by
  rw [iid_centered_fourth_expansion Z i₀ hind hid h4 hzero s]
  by_cases he : s = ∅
  · simp [he]
  have hn : 1 ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hm : 0 ≤ ∫ ω, Z i₀ ω ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hb := mul_le_mul_of_nonneg_left (integral_sq_sq_le_fourth h4)
    (show 0 ≤ 3 * (s.card : ℝ) * ((s.card : ℝ) - 1) by positivity)
  have hc : 0 ≤ 2 * (s.card : ℝ) * (∫ ω, Z i₀ ω ^ 4 ∂μ) := by positivity
  linarith only [hb, hc]

end SpontaneousStochasticity.Fourth
