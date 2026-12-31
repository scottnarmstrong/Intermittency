module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Two kinds of failure

Source: `sections/07-levels.tex:118` (*The multifractal structure*, end of Step 4 of the proof of Proposition 7.5). If
all of `n` surfaces fail one of two tests, at least half of them fail the same test. So bounds for the joint failures
of each kind separately are enough.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- If the events of each of the two kinds occur together over a set `J` with probability at most `q^{#J} + r`, then for all of the
`n` indices one of the two events occurs with probability at most `2^n (q^{⌊n/2⌋} + r)`. -/
theorem measure_iInter_union_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (F G : ℕ → Set Ω) {q r : ℝ≥0∞} (hq : q ≤ 1)
    (hF : ∀ J ⊆ Finset.range n, μ (⋂ j ∈ J, F j) ≤ q ^ J.card + r) (hG : ∀ J ⊆ Finset.range n, μ (⋂ j ∈ J, G j) ≤ q ^ J.card + r) :
    μ (⋂ j ∈ Finset.range n, (F j ∪ G j)) ≤ 2 ^ n * (q ^ (n / 2) + r) := by
  classical
  have h1 : (⋂ j ∈ Finset.range n, (F j ∪ G j)) ⊆
      ⋃ J ∈ (Finset.range n).powerset, (⋂ j ∈ J, F j) ∩ ⋂ j ∈ Finset.range n \ J, G j := by
    intro ω hω
    refine Set.mem_iUnion₂.2 ⟨(Finset.range n).filter fun j ↦ ω ∈ F j, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_, ?_⟩
    · exact Set.mem_iInter₂.2 fun j hj ↦ (Finset.mem_filter.1 hj).2
    · refine Set.mem_iInter₂.2 fun j hj ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter] at hj
      exact (Set.mem_iInter₂.1 hω j hj.1).resolve_left fun h ↦ hj.2 ⟨hj.1, h⟩
  calc _ ≤ ∑ J ∈ (Finset.range n).powerset, μ ((⋂ j ∈ J, F j) ∩ ⋂ j ∈ Finset.range n \ J, G j) :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _J ∈ (Finset.range n).powerset, (q ^ (n / 2) + r) := by
        refine Finset.sum_le_sum fun J hJ ↦ ?_
        have hJ' := Finset.mem_powerset.1 hJ
        have hc := Finset.card_sdiff_add_card_eq_card hJ'
        rw [Finset.card_range] at hc
        rcases le_total (n / 2) J.card with h | h
        · exact (measure_mono Set.inter_subset_left).trans ((hF J hJ').trans (add_le_add (pow_le_pow_right_of_le_one' hq h) le_rfl))
        · exact (measure_mono Set.inter_subset_right).trans ((hG _ Finset.sdiff_subset).trans
            (add_le_add (pow_le_pow_right_of_le_one' hq (by omega)) le_rfl))
    _ = _ := by rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul]; norm_cast

/-- `2^{m+1} ((m+1)^{-4⌊(m+1)/2⌋} + 2 e^{-m²}) ≤ e^{-Am}` for large `m`. -/
theorem eventually_joint_le (A : ℝ) : ∀ᶠ m : ℕ in atTop,
    (2 : ℝ≥0∞) ^ (m + 1) * (ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ ((m + 1) / 2) + 2 * ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-(A * m))) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hx).eventually_ge_atTop (|A| + 5), eventually_ge_atTop ⌈|A| + 7⌉₊] with m h1 h2
  simp only [Function.comp_apply] at h1
  have hm : |A| + 7 ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 h2)
  have hA := le_abs_self A
  have hA0 := abs_nonneg A
  have hx0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h3 : ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ ((m + 1) / 2) ≤ ENNReal.ofReal (Real.exp (-(2 * m * (|A| + 5)))) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.2 ?_
    have h4 : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * ((m + 1) / 2))
    have h5 : (m : ℝ) * (|A| + 5) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1) :=
      mul_le_mul h4 h1 (by positivity) (by positivity)
    linarith
  have h2' : (2 : ℝ≥0∞) ^ (m + 1) ≤ ENNReal.ofReal (Real.exp (m + 1)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ^ (m + 1) ≤ Real.exp 1 ^ (m + 1) := pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h6 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_one_gt_d9])
  calc _ ≤ ENNReal.ofReal (Real.exp (m + 1)) * (ENNReal.ofReal (Real.exp (-(2 * m * (|A| + 5)))) +
        ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (m + 1 - 2 * m * (|A| + 5)) + Real.exp (m + 1 + (1 - (m : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add, ← Real.exp_add, ← Real.exp_add]
        rfl
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : Real.exp (m + 1 - 2 * m * (|A| + 5)) ≤ Real.exp (-(A * m) - 1) := Real.exp_le_exp.2 (by nlinarith)
        have h8 : Real.exp (m + 1 + (1 - (m : ℝ) ^ 2)) ≤ Real.exp (-(A * m) - 1) := Real.exp_le_exp.2 (by nlinarith)
        have h9 : Real.exp (-(A * m) - 1) ≤ Real.exp (-(A * m)) / 2 := by
          rw [Real.exp_sub]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [Real.exp_one_gt_d9])
        linarith

end ScalarMultifractal.Levels.OneParent
