module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import QuenchedIntermittency.Moments.Second.PairSum
import Mathlib.Tactic.Ring

/-!
# The class sum for the second moment of a spatial average

`sections/12-order.tex`, Steps 8.2 and 8.3: the pairs of cells are sorted into the classes of their first
separated windows and a terminal class. The bound is stated for arbitrary nonnegative weights of the cells, so
that it serves the spatial average and the truncated average.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency

/-- **The class sum.** The cells `L` are grouped at each level `k` into windows `I k`. The pairs of
separated windows `R k` have the mixed moment `D k (q k a ^ s + q k b ^ s)`, the average of `q k` over
the windows is at most `O k`, and the average of the second moments of the cells is at most `T`. Every
pair of cells lies in the terminal class `S` or in separated windows of some level. -/
theorem orderSecond_classSum {Ω L K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype L] [Nonempty L] [Fintype K] {I J : K → Type*} [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    [∀ k, Fintype (J k)] (e : ∀ k, I k × J k ≃ L)
    (R : ∀ k, I k → I k → Prop) [∀ k, DecidableRel (R k)] (hR : ∀ k ⦃a b⦄, R k a b → R k b a)
    (S : L → L → Prop) [DecidableRel S] (hS : ∀ ⦃a b⦄, S a b → S b a)
    (hcover : ∀ a b, S a b ∨ ∃ k, R k ((e k).symm a).1 ((e k).symm b).1)
    {N : K → ℕ} {NT : ℕ} (hN : ∀ k a, (Finset.univ.filter (R k a)).card ≤ N k)
    (hNT : ∀ a, (Finset.univ.filter (S a)).card ≤ NT)
    {F : L → Ω → ℝ≥0∞} (hF : ∀ a, AEMeasurable (F a) μ)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (q : ∀ k, I k → ℝ≥0∞) (D O : K → ℝ≥0∞) (T : ℝ≥0∞)
    (hpair : ∀ k a b, R k a b →
      ∫⁻ ω, ((Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x, F (e k (a, x)) ω) *
        ((Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x, F (e k (b, x)) ω) ∂μ ≤ D k * (q k a ^ s + q k b ^ s))
    (hq : ∀ k, (Fintype.card (I k) : ℝ≥0∞)⁻¹ * ∑ a, q k a ≤ O k)
    (hT : (Fintype.card L : ℝ≥0∞)⁻¹ * ∑ a, ∫⁻ ω, F a ω ^ 2 ∂μ ≤ T) :
    ∫⁻ ω, ((Fintype.card L : ℝ≥0∞)⁻¹ * ∑ a, F a ω) ^ 2 ∂μ ≤
      2 * NT * (Fintype.card L : ℝ≥0∞)⁻¹ * T +
        ∑ k, D k * (2 * N k * (Fintype.card (I k) : ℝ≥0∞)⁻¹) * O k ^ s := by
  classical
  have hfin {c : ℕ} (hc : c ≠ 0) : (c : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hc)
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0∞, v = (Fintype.card L : ℝ≥0∞)⁻¹ := ⟨_, rfl⟩
  have hv₀ : v ≠ ∞ := hv ▸ hfin Fintype.card_ne_zero
  let P (a b : L) := ∫⁻ ω, F a ω * F b ω ∂μ
  have hfull : ∫⁻ ω, (v * ∑ a, F a ω) ^ 2 ∂μ = v ^ 2 * ∑ a, ∑ b, P a b := by
    have hprod (ω : Ω) : (v * ∑ a, F a ω) ^ 2 = v ^ 2 * ∑ a, ∑ b, F a ω * F b ω := by
      rw [mul_pow, pow_two (∑ a, F a ω), Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hv₀)]
    simpa only [ite_true] using
      congrArg (v ^ 2 * ·) (qisecond_lintegral_pairs (fun _ _ : L ↦ True) F hF)
  have hterm : v ^ 2 * (∑ a, ∑ b, if S a b then P a b else 0) ≤ 2 * NT * v * T := by
    let G (a : L) := ∫⁻ ω, F a ω ^ 2 ∂μ
    have hPG (a b : L) : P a b ≤ G a + G b := by
      rw [← lintegral_add_left' ((hF a).pow_const 2)]
      refine lintegral_mono fun ω ↦ ?_
      rcases le_total (F a ω) (F b ω) with h | h
      · exact (mul_le_mul' h le_rfl).trans ((pow_two (F b ω)).symm.trans_le le_add_self)
      · exact (mul_le_mul' le_rfl h).trans ((pow_two (F a ω)).symm.trans_le le_self_add)
    have hsum : (∑ a, ∑ b, if S a b then P a b else 0) ≤ 2 * NT * ∑ a, G a := by
      refine le_trans (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_)
        (qisecond_pair_weight_le S hS hNT G)
      split_ifs
      exacts [hPG a b, le_rfl]
    calc v ^ 2 * (∑ a, ∑ b, if S a b then P a b else 0) ≤ v ^ 2 * (2 * NT * ∑ a, G a) :=
          mul_le_mul' le_rfl hsum
      _ = 2 * NT * v * (v * ∑ a, G a) := by rw [pow_two]; ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (hv ▸ hT)
  have hclass (k : K) : v ^ 2 * (∑ a, ∑ b,
      if R k ((e k).symm a).1 ((e k).symm b).1 then P a b else 0) ≤
        D k * (2 * N k * (Fintype.card (I k) : ℝ≥0∞)⁻¹) * O k ^ s := by
    let S' (a b : L) : Prop := R k ((e k).symm a).1 ((e k).symm b).1
    let B (a : I k) (ω : Ω) := (Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x, F (e k (a, x)) ω
    have hB (a : I k) : AEMeasurable (B a) μ :=
      aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun x _ ↦ hF (e k (a, x)))
    refine le_trans ?_ ((qisecond_weighted_class_le_of_exponent (R k) (hR k) (hN k) hs₀ hs₁ (q k) (D k)
      _ (hpair k)).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hq k) hs₀.le)))
    rw [← qisecond_lintegral_pairs S' F hF, ← qisecond_lintegral_pairs (R k) B hB, hv,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (hfin Fintype.card_ne_zero)),
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (hfin Fintype.card_ne_zero))]
    exact lintegral_mono fun ω ↦ qisecond_reindex (e k) S' (R k) (fun _ _ h ↦ h) fun a ↦ F a ω
  rw [← hv, hfull]
  refine (mul_le_mul' le_rfl (qisecond_pair_cover
    (fun k a b ↦ R k ((e k).symm a).1 ((e k).symm b).1) S hcover P)).trans ?_
  rw [mul_add, Finset.mul_sum (s := (Finset.univ : Finset K))]
  exact add_le_add hterm (Finset.sum_le_sum fun k _ ↦ hclass k)

end QuenchedIntermittency
