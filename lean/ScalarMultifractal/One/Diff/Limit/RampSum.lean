module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp
import ScalarMultifractal.One.Blocks.Sums

/-! # The strong induction of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:538-545`, `:553-554`. The new term of the weighted trace is a sum over the cells `z`.
For each cell the space is split into the events `A j z` of the rungs `j < J` and the event `B z` that no rung is good.
On `A j z` the mass of the cell is compared with the mass of an annulus, and the weight of the cell with the weight of
index `n - j` on this annulus. -/

public section

open MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {Ω ι X : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {mX : MeasurableSpace X}

/-- One cell. -/
private theorem lintegral_cell_le {E B : Set Ω} {A : ℕ → Set Ω} {J : ℕ} (hE : MeasurableSet E)
    (hA : ∀ j < J, MeasurableSet (A j)) (hB : MeasurableSet B) (hsplit : ∀ ω ∈ E, (∃ j < J, ω ∈ A j) ∨ ω ∈ B)
    {V : Ω → ℝ≥0∞} (hV : Measurable V) :
    ∫⁻ ω, E.indicator 1 ω * V ω ∂P ≤ ∑ j ∈ Finset.range J, ∫⁻ ω, (E ∩ A j).indicator 1 ω * V ω ∂P +
      ∫⁻ ω, (E ∩ B).indicator 1 ω * V ω ∂P := by
  have hm {S : Set Ω} (hS : MeasurableSet S) : Measurable fun ω ↦ S.indicator (1 : Ω → ℝ≥0∞) ω * V ω :=
    (measurable_one.indicator hS).mul hV
  rw [← lintegral_finsetSum _ fun j hj ↦ hm (hE.inter (hA j (Finset.mem_range.1 hj))),
    ← lintegral_add_right _ (hm (hE.inter hB))]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    rcases hsplit ω hω with ⟨j, hj, hj'⟩ | h
    · refine le_add_right (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.2 hj)))
      rw [Set.indicator_of_mem (Set.mem_inter hω hj')]
    · refine le_add_left (le_of_eq ?_)
      rw [Set.indicator_of_mem (Set.mem_inter hω h)]
  · rw [Set.indicator_of_notMem hω, zero_mul]
    exact zero_le

/-- **One step of the ramp.** `T n` is the trace with the weight `w n`, `c z` the largest weight in the cell `z`, and
`V z` the mass of the subcells of `z` near the new faces. -/
theorem lintegral_ramp_step_le {τ : Ω → Measure X} {T : ℕ → Ω → ℝ≥0∞} {w : ℕ → X → ℝ≥0∞} {a Kl κl : ℝ≥0∞}
    (ha : a ≠ ∞) {n J : ℕ} {Z : Finset ι} {c : ι → ℝ≥0∞} (hcK : ∀ z ∈ Z, c z ≤ Kl) (hK : Kl ≠ ∞)
    {V : ι → Ω → ℝ≥0∞} (hV : ∀ z ∈ Z, c z ≠ 0 → Measurable (V z))
    (hT : ∀ ω, T (n + 1) ω ≤ T n ω + a * ∑ z ∈ Z, c z * V z ω)
    {E : Set Ω} {A : ℕ → ι → Set Ω} {B : ι → Set Ω} (hE : MeasurableSet E)
    (hA : ∀ j < J, ∀ z ∈ Z, MeasurableSet (A j z)) (hB : ∀ z ∈ Z, MeasurableSet (B z))
    (hsplit : ∀ z ∈ Z, ∀ ω ∈ E, (∃ j < J, ω ∈ A j z) ∨ ω ∈ B z) {S : ℕ → ι → Set X} {κ p Q : ℕ → ℝ≥0∞}
    (hp : ∀ j < J, p j ≠ ∞) (hQ : ∀ j < J, Q j ≠ ∞)
    (hrung : ∀ j < J, ∀ z ∈ Z, c z ≠ 0 → ∫⁻ ω, (E ∩ A j z).indicator 1 ω * V z ω ∂P ≤
      κ j * ∫⁻ ω, E.indicator 1 ω * τ ω (S j z) ∂P)
    (hlast : ∀ z ∈ Z, c z ≠ 0 → ∫⁻ ω, (E ∩ B z).indicator 1 ω * V z ω ∂P ≤ κl)
    (hcmp : ∀ j < J, ∀ z ∈ Z, ∀ ω, c z * τ ω (S j z) ≤ p j * ∫⁻ y in S j z, w (n - j) y ∂τ ω)
    (hov : ∀ j < J, ∀ ω, ∑ z ∈ Z, ∫⁻ y in S j z, w (n - j) y ∂τ ω ≤ Q j * T (n - j) ω) :
    ∫⁻ ω, E.indicator 1 ω * T (n + 1) ω ∂P ≤ ∫⁻ ω, E.indicator 1 ω * T n ω ∂P +
      a * (∑ j ∈ Finset.range J, κ j * p j * Q j * ∫⁻ ω, E.indicator 1 ω * T (n - j) ω ∂P + Z.card * (Kl * κl)) := by
  have hct (z) (hz : z ∈ Z) : c z ≠ ∞ := ne_top_of_le_ne_top hK (hcK z hz)
  have hEV (z) (hz : z ∈ Z) : Measurable fun ω ↦ c z * (E.indicator (1 : Ω → ℝ≥0∞) ω * V z ω) := by
    by_cases h : c z = 0
    · simp only [h, zero_mul]; exact measurable_const
    · exact ((measurable_one.indicator hE).mul (hV z hz h)).const_mul _
  have h1 : ∫⁻ ω, E.indicator 1 ω * T (n + 1) ω ∂P ≤ ∫⁻ ω, E.indicator 1 ω * T n ω ∂P +
      a * ∑ z ∈ Z, c z * ∫⁻ ω, E.indicator 1 ω * V z ω ∂P := by
    rw [Finset.sum_congr rfl fun z hz ↦ (lintegral_const_mul' (c z) _ (hct z hz)).symm,
      ← lintegral_finsetSum _ hEV, ← lintegral_const_mul' _ _ ha,
      ← lintegral_add_right _ ((Finset.measurable_fun_sum _ hEV).const_mul a)]
    refine lintegral_mono fun ω ↦ (mul_le_mul_right (hT ω) _).trans_eq ?_
    rw [mul_add, mul_left_comm, Finset.mul_sum]
    simp only [mul_left_comm]
  refine h1.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
  have h2 (z) (hz : z ∈ Z) : c z * ∫⁻ ω, E.indicator 1 ω * V z ω ∂P ≤
      ∑ j ∈ Finset.range J, κ j * p j * ∫⁻ ω, E.indicator 1 ω * ∫⁻ y in S j z, w (n - j) y ∂τ ω ∂P + Kl * κl := by
    by_cases h : c z = 0
    · rw [h, zero_mul]; exact zero_le
    refine (mul_le_mul_right (lintegral_cell_le hE (fun j hj ↦ hA j hj z hz) (hB z hz) (hsplit z hz)
      (hV z hz h)) _).trans ?_
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) (mul_le_mul' (hcK z hz) (hlast z hz h))
    have hj := Finset.mem_range.1 hj
    refine (mul_le_mul_right (hrung j hj z hz h) _).trans ?_
    rw [mul_left_comm, mul_assoc (κ j)]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (hct z hz), ← lintegral_const_mul' _ _ (hp j hj)]
    refine lintegral_mono fun ω ↦ ?_
    rw [mul_left_comm, mul_left_comm (p j)]
    exact mul_le_mul_right (hcmp j hj z hz ω) _
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  refine add_le_add_left (Finset.sum_le_sum fun j hj ↦ ?_) _
  have hj := Finset.mem_range.1 hj
  rw [← Finset.mul_sum, mul_assoc _ (Q j)]
  refine mul_le_mul_right ?_ _
  refine (sum_lintegral_le _ _ _).trans ?_
  rw [← lintegral_const_mul' _ _ (hQ j hj)]
  refine lintegral_mono fun ω ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_right (hov j hj ω) _

/-- **The strong induction.** -/
theorem ramp_induction {e : ℕ → ℝ≥0∞} {a κ₀ : ℝ≥0∞} {T : ℕ} (h0 : e 1 ≤ κ₀) (h0' : e 0 ≤ κ₀)
    {q : ℕ → ℕ → ℝ≥0∞} {r : ℕ → ℝ≥0∞} {J : ℕ → ℕ}
    (hstep : ∀ n, 1 ≤ n → n < T →
      e (n + 1) ≤ e n + a * (∑ j ∈ Finset.range (J n), q n j * e (n - j) + r n))
    (hq : ∀ n, 1 ≤ n → n < T → a * ∑ j ∈ Finset.range (J n), q n j ≤ ENNReal.ofReal (1 / 4))
    (hr : ∀ n, 1 ≤ n → n < T → a * r n ≤ ENNReal.ofReal (1 / 4) * κ₀) {n : ℕ} (hn : n ≤ T) :
    e n ≤ ENNReal.ofReal ((3 / 2) ^ n) * κ₀ := by
  have h1 (m : ℕ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((3 / 2) ^ m) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact h0'.trans (le_mul_of_one_le_left' (h1 0))
    · exact h0.trans (le_mul_of_one_le_left' (h1 _))
    have hn1 : 1 ≤ n + 1 := by lia
    have hnT : n + 1 < T := hn
    set K := ENNReal.ofReal ((3 / 2) ^ (n + 1)) * κ₀ with hK
    have h2 (m : ℕ) (hm : m ≤ n + 1) : e m ≤ K :=
      (ih m (by lia) (by lia)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_right₀ (by norm_num) hm)) _)
    calc e (n + 1 + 1) ≤ _ := hstep (n + 1) hn1 hnT
      _ ≤ K + a * (∑ j ∈ Finset.range (J (n + 1)), q (n + 1) j * K + r (n + 1)) := by
        refine add_le_add (h2 _ le_rfl) (mul_le_mul_right (add_le_add_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (h2 _ (Nat.sub_le _ _)) _) _) _)
      _ = K + ((a * ∑ j ∈ Finset.range (J (n + 1)), q (n + 1) j) * K + a * r (n + 1)) := by
        rw [← Finset.sum_mul, mul_add, mul_assoc]
      _ ≤ K + (ENNReal.ofReal (1 / 4) * K + ENNReal.ofReal (1 / 4) * K) := by
        refine add_le_add_right (add_le_add (mul_le_mul_left (hq _ hn1 hnT) _)
          ((hr _ hn1 hnT).trans (mul_le_mul_right (le_mul_of_one_le_left' (h1 _)) _))) _
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← one_add_mul, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), hK, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          pow_succ _ (n + 1), mul_comm ((3 / 2 : ℝ) ^ (n + 1))]
        norm_num

end ScalarMultifractal.One.Diff.Limit
