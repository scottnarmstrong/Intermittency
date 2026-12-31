module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.ABKTheoremBP3

/-! # Chernoff's estimate for the coloured average

For `sections/10-bounded.tex:63–65`, the total deviation can be allocated equally to colour classes.
This uses the total number of cells and holds for colour classes of uneven sizes.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization.IndependentSums
open scoped ENNReal

namespace QuenchedIntermittency

/-- An exponential moment bound within each colour bounds the tail of the entire
average at the scale of the total sample size. -/
theorem coloured_average_tail {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset ι) (hS : S.Nonempty)
    (colour : ι → κ) (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (hind : ∀ b : κ, iIndepFun (fun (i : ↥(S.filter (fun i ↦ colour i = b))) ↦ Y i) μ)
    {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a)
    (hInt : ∀ i ∈ S, Integrable (fun ω ↦ Real.exp (lam * Y i ω)) μ)
    (hmgf : ∀ i ∈ S, mgf (Y i) μ lam ≤ Real.exp a)
    {t : ℝ} (ht : 2 * Fintype.card κ * a / lam ≤ t) :
    μ {ω | t < (S.card : ℝ)⁻¹ * ∑ i ∈ S, Y i ω} ≤
      ENNReal.ofReal (Fintype.card κ * Real.exp (-(lam * t * S.card / (2 * Fintype.card κ)))) := by
  classical
  let K : ℝ := Fintype.card κ
  let N : ℝ := S.card
  let T (b : κ) := S.filter fun i ↦ colour i = b
  let u := N * t / K
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < N := Nat.cast_pos.mpr hS.card_pos
  have hcover : {ω | t < (S.card : ℝ)⁻¹ * ∑ i ∈ S, Y i ω} ⊆
      ⋃ b : κ, {ω | u < ∑ i ∈ T b, Y i ω} := by
    intro ω hω
    by_contra hn
    have hc (b : κ) : ∑ i ∈ T b, Y i ω ≤ u := by
      exact le_of_not_gt fun hb ↦ hn (Set.mem_iUnion.2 ⟨b, hb⟩)
    have hsum : ∑ b : κ, ∑ i ∈ T b, Y i ω = ∑ i ∈ S, Y i ω :=
      Finset.sum_fiberwise_eq_sum_filter _ _ colour (fun i ↦ Y i ω) |>.trans
        (Finset.sum_congr (by simp) fun _ _ ↦ rfl)
    have hle : ∑ i ∈ S, Y i ω ≤ N * t := by
      rw [← hsum]
      calc
        _ ≤ ∑ _b : κ, u := Finset.sum_le_sum fun b _ ↦ hc b
        _ = N * t := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← show
            (Fintype.card κ : ℝ) = K from rfl, u]; field_simp [hK.ne']
    have hcontra := (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN.le))
    rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] at hcontra
    exact (not_lt_of_ge hcontra) hω
  have hOne (b : κ) :
      μ {ω | u < ∑ i ∈ T b, Y i ω} ≤
        ENNReal.ofReal (Real.exp (-(lam * t * N / (2 * K)))) := by
    let V := ↥(T b)
    have hi (i : V) : i.val ∈ S := (Finset.mem_filter.1 i.property).1
    have ht' := measureReal_upperTailEvent_finset_sum_le_exp_of_iIndepFun_of_mgf_le_exp
      (s := (Finset.univ : Finset V)) (a := u) (v := fun _ ↦ a)
      (hind b) (fun i ↦ hY i) hlam.le (fun i _ ↦ hInt i (hi i)) (fun i _ ↦ hmgf i (hi i))
    have hattach (ω : Ω) : ∑ i : V, Y i ω = ∑ i ∈ T b, Y i ω :=
      by simpa only [Finset.attach_eq_univ] using Finset.sum_attach (T b) (fun i ↦ Y i ω)
    simp only [upperTailEvent, hattach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show Fintype.card V = (T b).card from Fintype.card_coe (T b)] at ht'
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (ht'.trans (Real.exp_le_exp.mpr ?_))
    have hcard : ((T b).card : ℝ) ≤ N := by
      change ((T b).card : ℝ) ≤ (S.card : ℝ)
      exact_mod_cast (Finset.card_filter_le S (fun i ↦ colour i = b))
    have ht₀ := (div_le_iff₀ hlam).1 ht
    have hs : N * a ≤ lam * t * N / (2 * K) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * K)).2
      have hh := mul_le_mul_of_nonneg_right ht₀ hN.le
      linarith only [hh, show N * a * (2 * K) = (2 * K * a) * N by ring,
        show lam * t * N = (t * lam) * N by ring]
    have hu : lam * u = 2 * (lam * t * N / (2 * K)) := by dsimp only [u]; ring
    linarith only [mul_le_mul_of_nonneg_right hcard ha, hs, hu]
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hOne).trans_eq ?_))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end QuenchedIntermittency
