module

public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Assembling four coefficients into a cubic root expansion -/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

/-- Assemble the four coefficients with a common bound for the positive degrees. -/
theorem exists_root_cubic {Ω Atom : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {Y countExp : Ω → ℝ≥0∞}
    {error : Atom × ℕ → Ω → ℝ≥0∞} (atom : Atom)
    {f₀ f : Ω → ℝ≥0∞} (h₀ : Measurable[outside] f₀) (hf : Measurable[outside] f)
    (hy : ∀ᵐ ω ∂μ, Y ω ≤ f₀ ω +
      f ω * (error (atom, 0) ω + error (atom, 0) ω ^ 2 + error (atom, 0) ω ^ 3)) :
    ∃ E : Expansion (m := m) (Option (Fin 3)) μ outside countExp error Y,
      (∀ j, (E.index j).rate = 0 ∧
        ∃ n ≤ 3, (E.index j).factors = List.replicate n (atom, 0)) ∧
      ∀ CX prof q, E.norm CX prof q =
        eLpNorm f₀ q μ + (prof 0 + (prof 0) ^ 2 + (prof 0) ^ 3) * eLpNorm f q μ := by
  let index : Option (Fin 3) → PureIndex Atom
    | none => ⟨0, []⟩
    | some j => ⟨0, List.replicate (j.val + 1) (atom, 0)⟩
  let coeff : Option (Fin 3) → Ω → ℝ≥0∞
    | none => f₀
    | some _ => f
  refine ⟨⟨coeff, fun j ↦ by cases j <;> assumption, index, ?_⟩, ?_, ?_⟩
  · filter_upwards [hy] with ω hω
    refine hω.trans_eq ?_
    rw [tsum_fintype, Fintype.sum_option, Fin.sum_univ_three]
    simp only [coeff, index, PureIndex.eval, pow_zero, List.map_nil, List.prod_nil, one_mul,
      mul_one, List.map_replicate, List.prod_replicate, Fin.val_zero, Fin.val_one,
      Fin.val_two, zero_add, Nat.reduceAdd, pow_one]
    ring
  · rintro (_ | j)
    · exact ⟨rfl, 0, by decide, rfl⟩
    · exact ⟨rfl, j.val + 1, by omega, rfl⟩
  · intro CX prof q
    rw [Expansion.norm, tsum_fintype, Fintype.sum_option, Fin.sum_univ_three]
    simp only [coeff, index, PureIndex.profile, Nat.zero_min, pow_zero, one_mul, List.map_nil,
      List.prod_nil, mul_one, List.map_replicate, List.prod_replicate, Fin.val_zero, Fin.val_one,
      Fin.val_two, zero_add, Nat.reduceAdd, pow_one]
    ring

/-- An exponential discount in the gap absorbs the fourth power from the moments. -/
theorem exists_root_gap_discount {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s z : ℝ}, s₀ ≤ s → 0 ≤ z →
      (3 : ℝ) ^ (-s * z) * (1 + z) ^ 4 ≤ C := by
  let a := s₀ * Real.log 3 / 4
  have ha : 0 < a := div_pos (mul_pos hs₀ (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨(1 + a⁻¹) ^ 4, one_le_pow₀ (le_add_of_nonneg_right (inv_nonneg.2 ha.le)), ?_⟩
  intro s z hs hz
  have he : 1 + z ≤ (1 + a⁻¹) * Real.exp (a * z) := by
    have h₁ : 1 ≤ Real.exp (a * z) := Real.one_le_exp (mul_nonneg ha.le hz)
    have h₂ : z ≤ a⁻¹ * Real.exp (a * z) := by
      rw [inv_mul_eq_div, le_div_iff₀ ha]
      have h := Real.add_one_le_exp (a * z)
      linarith only [h]
    rw [add_mul, one_mul]
    exact add_le_add h₁ h₂
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4)
    (Real.rpow_nonneg zero_le_three _)).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_def_of_pos three_pos, mul_left_comm, ← Real.exp_add]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  dsimp only [a]
  norm_num
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs)
    (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) hz)
  linarith only [h]

end AnomalousScaling.Root
