module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The almost sure bound (Section 14.2, Step 8)

Source: `sections/14b-one.tex:576-578`. For countably many triples `(k, M, r)` a bound `C e^{-2T}` of the mean of a
nonnegative variable gives `e^{-T}` times a positive variable for all large `T`, almost surely. The bound for `M`
is needed only on the event `G r M`, and almost surely these events hold for all large `M`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- One triple: almost surely `Y_T ≤ e^{-T} c` for all large `T`, for every `c > 0`. -/
private theorem ae_eventually_le {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ T, AEMeasurable (Y T) P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ T ≥ 2, ∫⁻ ω, Y T ω ∂P ≤ C * ENNReal.ofReal (Real.exp (-(2 * T)))) :
    ∀ᵐ ω ∂P, ∀ c : ℝ≥0∞, c ≠ 0 → ∀ᶠ T : ℕ in atTop, Y T ω ≤ ENNReal.ofReal (Real.exp (-T)) * c := by
  have h1 : ∫⁻ ω, ∑' T : ℕ, ENNReal.ofReal (Real.exp ((T + 2 : ℕ) : ℝ)) * Y (T + 2) ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun T ↦ (hY _).const_mul _]
    have hs : Summable fun T : ℕ ↦ Real.exp (-1) ^ T :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num))
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hs.tsum_ofReal_ne_top) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun T ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h (T + 2) (by lia)) _).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_nat_mul]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    push_cast; linarith
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun T ↦ (hY _).const_mul _) h1] with ω hω c hc
  have h2 := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne).eventually_lt_const (pos_iff_ne_zero.2 hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine eventually_atTop.2 ⟨N + 2, fun T hT ↦ ?_⟩
  have h3 := (hN (T - 2) (by lia)).le
  rw [Nat.sub_add_cancel (by lia)] at h3
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simpa using Real.exp_pos _))
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3

/-- **The almost sure bound.** `X k M r T` is the mass of the bad cells, `m` the total mass, `adm k M` the condition
on `M` for the parameter `k`. -/
theorem ae_quenched_of_moments {m : Ω → ℝ≥0∞} {X : ℕ → ℕ → ℕ → ℕ → Ω → ℝ≥0∞} {R : ℕ → ℕ}
    {G : ℕ → ℕ → Set Ω} (hG : ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ∀ r < R M, ω ∈ G r M)
    {adm : ℕ → ℕ → Prop} (hadm : ∀ k, ∃ᶠ M : ℕ in atTop, adm k M)
    (h : ∀ k M, adm k M → ∀ r < R M, ∃ (Y : ℕ → Ω → ℝ≥0∞) (C : ℝ≥0∞), (∀ T, AEMeasurable (Y T) P) ∧ C ≠ ∞ ∧
      (∀ T ≥ 2, ∫⁻ ω, Y T ω ∂P ≤ C * ENNReal.ofReal (Real.exp (-(2 * T)))) ∧
      ∀ᵐ ω ∂P, ω ∈ G r M → ∀ T ≥ 2,
        X k M r T ω ≤ ENNReal.ofReal (Real.exp (-(2 * T))) * m ω + Y T ω) :
    ∀ᵐ ω ∂P, m ω ≠ 0 → ∀ k, ∃ M T₀ : ℕ, 0 < M ∧ ∀ r < R M, ∀ T ≥ T₀,
      X k M r T ω ≤ ENNReal.ofReal (Real.exp (-T)) * m ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ k M, adm k M → ∀ r < R M, ω ∈ G r M → m ω ≠ 0 → ∀ᶠ T : ℕ in atTop,
      X k M r T ω ≤ ENNReal.ofReal (Real.exp (-T)) * m ω := by
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun M ↦ ?_
    by_cases hk : adm k M
    · refine .mono (ae_all_iff.2 fun r ↦ ?_) fun ω hω _ ↦ hω
      by_cases hr : r < R M
      · obtain ⟨Y, C, hY, hC, hYC, hX⟩ := h k M hk r hr
        filter_upwards [hX, ae_eventually_le hY hC hYC] with ω h2 h3 _ hG hm0
        filter_upwards [h3 (m ω / 2) (ENNReal.half_pos hm0).ne', eventually_ge_atTop 2] with T h4 h5
        refine (h2 hG T h5).trans ((add_le_add (?_ : _ ≤ ENNReal.ofReal (Real.exp (-T)) * (m ω / 2)) h4).trans_eq ?_)
        · rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
          refine mul_le_mul_left ?_ _
          rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
            rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h6 : Real.exp (-(2 * T)) = Real.exp (-T) * (Real.exp T)⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
          rw [h6]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ two_pos ?_) (Real.exp_pos _).le
          have : (2 : ℝ) ≤ T := by exact_mod_cast h5
          linarith [Real.add_one_le_exp (T : ℝ)]
        · rw [← mul_add, ENNReal.add_halves]
      · exact .of_forall fun _ h' ↦ absurd h' hr
    · exact .of_forall fun _ h' ↦ absurd h' hk
  filter_upwards [h1, hG] with ω h1 hG hm0 k
  obtain ⟨M, hM, hM0, hGM⟩ := ((hadm k).and_eventually ((eventually_gt_atTop 0).and hG)).exists
  have h2 : ∀ᶠ T : ℕ in atTop, ∀ r ∈ Finset.range (R M),
      X k M r T ω ≤ ENNReal.ofReal (Real.exp (-T)) * m ω :=
    (Finset.eventually_all _).2 fun r hr ↦
      h1 k M hM r (Finset.mem_range.1 hr) (hGM r (Finset.mem_range.1 hr)) hm0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h2
  exact ⟨M, T₀, hM0, fun r hr T hT ↦ hT₀ T hT r (Finset.mem_range.2 hr)⟩

end ScalarMultifractal.One.Diff.Limit
