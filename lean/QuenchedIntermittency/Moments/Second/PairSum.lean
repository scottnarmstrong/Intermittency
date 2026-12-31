module

public import QuenchedIntermittency.Moments.Scales.Near.Average
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import LagrangianIntermittency.Peclet.Upper.Holder3

/-! # Finite pair sums and reindexing by windows -/

public section

open scoped ENNReal

open MeasureTheory

namespace QuenchedIntermittency

/-- A symmetric relation with at most `N` partners per vertex counts each
one-vertex weight at most `N` times in each position of an ordered pair. -/
theorem qisecond_pair_weight_le {I : Type*} [Fintype I] (R : I → I → Prop)
    [DecidableRel R] (hsym : ∀ ⦃a b⦄, R a b → R b a) {N : ℕ}
    (hN : ∀ a, (Finset.univ.filter (R a)).card ≤ N) (f : I → ℝ≥0∞) :
    (∑ a, ∑ b, if R a b then f a + f b else 0) ≤ 2 * N * ∑ a, f a := by
  have hrow (a : I) : (∑ b, if R a b then f a else 0) ≤ N * f a := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hN a) le_rfl
  have hcol : (∑ a, ∑ b, if R a b then f b else 0) =
      ∑ a, ∑ b, if R a b then f a else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [show R b a ↔ R a b from ⟨fun h ↦ hsym h, fun h ↦ hsym h⟩]
  simp_rw [ite_add_zero, Finset.sum_add_distrib]
  rw [hcol, ← two_mul, mul_assoc]
  apply mul_le_mul' le_rfl
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ hrow a

/-- Jensen's inequality bounds the contribution from a class using its
maximum multiplicity and the average oscillation over the windows, for a power `s ∈ (0, 1]`. -/
theorem qisecond_weighted_class_le_of_exponent {I : Type*} [Fintype I] [Nonempty I]
    (R : I → I → Prop) [DecidableRel R] (hsym : ∀ ⦃a b⦄, R a b → R b a) {N : ℕ}
    (hN : ∀ a, (Finset.univ.filter (R a)).card ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (Q : I → ℝ≥0∞) (A : ℝ≥0∞) (F : I → I → ℝ≥0∞)
    (hF : ∀ a b, R a b → F a b ≤ A * (Q a ^ s + Q b ^ s)) :
    (Fintype.card I : ℝ≥0∞)⁻¹ ^ 2 * (∑ a, ∑ b, if R a b then F a b else 0) ≤
      A * (2 * N * (Fintype.card I : ℝ≥0∞)⁻¹) *
        (((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a, Q a) ^ s) := by
  let v : ℝ≥0∞ := (Fintype.card I : ℝ≥0∞)⁻¹
  have hsum : (∑ a, ∑ b, if R a b then F a b else 0) ≤
      A * (2 * N * ∑ a, Q a ^ s) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (qisecond_pair_weight_le R hsym hN _))
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
      split_ifs with hab
      · exact hF a b hab
      · simp only [mul_zero]
        exact le_rfl
  refine (mul_le_mul' le_rfl hsum).trans ?_
  calc
    v ^ 2 * (A * (2 * N * ∑ a, Q a ^ s)) =
        A * (2 * N * v) * (v * ∑ a, Q a ^ s) := by rw [pow_two]; ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (LagrangianIntermittency.lipeu_avg_rpow_le hs₀ hs₁ Q)

/-- Jensen's inequality bounds the contribution from a class using its
maximum multiplicity and the average oscillation over the windows. -/
theorem qisecond_weighted_class_le {I : Type*} [Fintype I] [Nonempty I]
    (R : I → I → Prop) [DecidableRel R] (hsym : ∀ ⦃a b⦄, R a b → R b a) {N : ℕ}
    (hN : ∀ a, (Finset.univ.filter (R a)).card ≤ N)
    (Q : I → ℝ≥0∞) (A : ℝ≥0∞) (F : I → I → ℝ≥0∞)
    (hF : ∀ a b, R a b → F a b ≤ A * (Q a ^ (7 / 10 : ℝ) + Q b ^ (7 / 10 : ℝ))) :
    (Fintype.card I : ℝ≥0∞)⁻¹ ^ 2 * (∑ a, ∑ b, if R a b then F a b else 0) ≤
      A * (2 * N * (Fintype.card I : ℝ≥0∞)⁻¹) *
        (((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a, Q a) ^ (7 / 10 : ℝ)) :=
  qisecond_weighted_class_le_of_exponent R hsym hN (by norm_num) (by norm_num) Q A F hF

/-- A finite family of classes covers the pair sum if each pair belongs to
some class or to the terminal class. Overlaps only increase the bound. -/
theorem qisecond_pair_cover {I K : Type*} [Fintype I] [Fintype K]
    (R : K → I → I → Prop) [∀ k, DecidableRel (R k)]
    (S : I → I → Prop) [DecidableRel S] (hcover : ∀ a b, S a b ∨ ∃ k, R k a b)
    (F : I → I → ℝ≥0∞) :
    (∑ a, ∑ b, F a b) ≤
      (∑ a, ∑ b, if S a b then F a b else 0) +
        ∑ k, ∑ a, ∑ b, if R k a b then F a b else 0 := by
  calc
    _ ≤ ∑ a, ∑ b, ((if S a b then F a b else 0) +
        ∑ k, if R k a b then F a b else 0) := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      rcases hcover a b with h | ⟨k, hk⟩
      · exact (ite_eq_left h).symm.trans_le le_self_add
      · have hk' : F a b ≤ ∑ j, if R j a b then F a b else 0 :=
          (ite_eq_left hk).symm.trans_le
            (Finset.single_le_sum (f := fun j ↦ if R j a b then F a b else 0)
              (fun _ _ ↦ bot_le) (Finset.mem_univ k))
        exact hk'.trans le_add_self
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ a, ∑ b, ∑ k, if R k a b then F a b else 0) =
            ∑ a, ∑ k, ∑ b, if R k a b then F a b else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm

/-- Finite sums of measurable pair moments commute with the shell integral. -/
theorem qisecond_lintegral_pairs {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    (R : I → I → Prop) [DecidableRel R] (F : I → Ω → ℝ≥0∞)
    (hF : ∀ a, AEMeasurable (F a) μ) :
    (∫⁻ ω, ∑ a, ∑ b, if R a b then F a ω * F b ω else 0 ∂μ) =
      ∑ a, ∑ b, if R a b then (∫⁻ ω, F a ω * F b ω ∂μ) else 0 := by
  have hm (a b) : AEMeasurable (fun ω ↦ if R a b then F a ω * F b ω else 0) μ := by
    split_ifs
    · exact (hF a).mul (hF b)
    · exact aemeasurable_const
  rw [lintegral_finsetSum' _ (fun a _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦ hm a b)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_finsetSum' _ (fun b _ ↦ hm a b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · rfl
  · exact lintegral_zero

/-- A class of fine-cell pairs covered by window pairs is bounded by the
window-pair sum with each fine weight averaged over the cells of its window. -/
theorem qisecond_reindex {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
    (e : I × J ≃ L) (S : L → L → Prop) [DecidableRel S] (R : I → I → Prop) [DecidableRel R]
    (hcover : ∀ a b, S a b → R (e.symm a).1 (e.symm b).1) (F : L → ℝ≥0∞) :
    (Fintype.card L : ℝ≥0∞)⁻¹ ^ 2 * (∑ a, ∑ b, if S a b then F a * F b else 0) ≤
      (Fintype.card I : ℝ≥0∞)⁻¹ ^ 2 * ∑ a, ∑ b, if R a b then
        ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ x, F (e (a, x))) *
        ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ y, F (e (b, y))) else 0 := by
  let v : ℝ≥0∞ := (Fintype.card J : ℝ≥0∞)⁻¹
  have hcard : (Fintype.card L : ℝ≥0∞)⁻¹ ^ 2 =
      (Fintype.card I : ℝ≥0∞)⁻¹ ^ 2 * v ^ 2 := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)), mul_pow]
  rw [hcard, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hsum (g : L → ℝ≥0∞) : (∑ z, g z) = ∑ a, ∑ x, g (e (a, x)) := by
    rw [← e.sum_comp g, Fintype.sum_prod_type]
  rw [hsum (fun a ↦ ∑ b, if S a b then F a * F b else 0), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simp_rw [hsum (fun b ↦ if S (e (a, _)) b then F (e (a, _)) * F b else 0)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hab : R a b
  · simp only [ite_eq_left hab, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs
    · exact le_of_eq (by rw [pow_two]; dsimp [v]; ac_rfl)
    · rw [mul_zero]
      exact bot_le
  · rw [ite_eq_right hab]
    have hzero (x y : J) : ¬ S (e (a, x)) (e (b, y)) :=
      fun h ↦ hab (by simpa only [Equiv.symm_apply_apply] using hcover _ _ h)
    simp only [hzero, ite_false, Finset.sum_const_zero, mul_zero, le_refl]

end QuenchedIntermittency
