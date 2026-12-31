module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import MatrixChaos.Spectra.Tilt.DecayRecursion
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Inverse moments from a recursion for the small values (`12-spectra.tex:90`): a mean and a higher
moment start the recursion, by the Paley–Zygmund inequality, and the tails are summed. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

universe u v

/-- A nonnegative variable of mean one with a moment of order `s > 1` is not concentrated below
one half. -/
private theorem measure_le_half_le {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) (h1 : ∫⁻ ω, Z ω ∂P = 1)
    {s K : ℝ} (hs : 1 < s) (hK : 1 ≤ K) (hm : ∫⁻ ω, Z ω ^ s ∂P ≤ ENNReal.ofReal K) :
    P.real {ω | Z ω ≤ ENNReal.ofReal (1 / 2)} ≤ 1 - (1 / (2 * K)) ^ s.conjExponent := by
  have hs0 : 0 < s := one_pos.trans hs
  have hpq := Real.HolderConjugate.conjExponent hs
  have hq0 : 0 < s.conjExponent := hpq.symm.pos
  let A := {ω | Z ω ≤ ENNReal.ofReal (1 / 2)}
  have hA : NullMeasurableSet A P := hZ.nullMeasurableSet_preimage measurableSet_Iic
  let I : Ω → ℝ≥0∞ := Aᶜ.indicator 1
  have hI : AEMeasurable I P := (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ hA.compl
  have hIq : ∫⁻ ω, I ω ^ s.conjExponent ∂P = P Aᶜ := by
    rw [← lintegral_indicator_one₀ hA.compl]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ Aᶜ
    · simp [I, hω]
    · simp [I, hω, ENNReal.zero_rpow_of_pos hq0]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hZ hI
  have hsplit (ω : Ω) : Z ω ≤ ENNReal.ofReal (1 / 2) + (Z * I) ω := by
    by_cases hω : ω ∈ A
    · exact le_add_right hω
    · have : I ω = 1 := indicator_of_mem hω _
      rw [Pi.mul_apply, this, mul_one]
      exact le_add_self
  have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) +
      ENNReal.ofReal K * P Aᶜ ^ (1 / s.conjExponent) := by
    calc
      1 = ∫⁻ ω, Z ω ∂P := h1.symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (1 / 2) + (Z * I) ω ∂P := lintegral_mono hsplit
      _ = ENNReal.ofReal (1 / 2) + ∫⁻ ω, (Z * I) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        rw [hIq] at hH
        refine add_le_add le_rfl (hH.trans (mul_le_mul_left ?_ _))
        refine (ENNReal.rpow_le_rpow hm (by positivity)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          K ^ (1 / s) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK
            ((div_le_one hs0).2 hs.le)
          _ = K := Real.rpow_one K
  have hPt : P Aᶜ ≠ ⊤ := measure_ne_top _ _
  have h₂ : 1 ≤ 1 / 2 + K * P.real Aᶜ ^ (1 / s.conjExponent) := by
    have h := ENNReal.toReal_mono (by finiteness) h₁
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith),
      ← ENNReal.toReal_rpow] at h
  have h₃ : 1 / (2 * K) ≤ P.real Aᶜ ^ (1 / s.conjExponent) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h₄ : (1 / (2 * K)) ^ s.conjExponent ≤ P.real Aᶜ := by
    refine (Real.rpow_le_rpow (by positivity) h₃ hq0.le).trans_eq ?_
    rw [← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have h₅ : P.real Aᶜ = 1 - P.real A := by
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub₀ hA,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-- Exponential lower tails of rate larger than `p` give the inverse moment of order `p`. -/
private theorem lintegral_rpow_neg_le_of_tail {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) {p K : ℝ} (hp : 0 < p)
    (hK : 0 ≤ K) (ht : ∀ n : ℕ, P {ω | Z ω ≤ ENNReal.ofReal (Real.exp (-n))} ≤
      ENNReal.ofReal (K * Real.exp (-((p + 1) * n)))) :
    ∫⁻ ω, Z ω ^ (-p) ∂P ≤
      ENNReal.ofReal (1 + K * Real.exp p * (1 - Real.exp (-1))⁻¹) := by
  let A (n : ℕ) := {ω | Z ω ≤ ENNReal.ofReal (Real.exp (-n))}
  have hA n : NullMeasurableSet (A n) P := hZ.nullMeasurableSet_preimage measurableSet_Iic
  let c (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (p * (n + 1)))
  have hpoint (ω : Ω) : Z ω ^ (-p) ≤ 1 + ∑' n, (A n).indicator (fun _ => c n) ω := by
    rcases le_or_gt 1 (Z ω) with h1 | h1
    · refine le_add_right ?_
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow h1 hp)
    rcases eq_or_ne (Z ω) 0 with h0 | h0
    · have hall n : (A n).indicator (fun _ => c n) ω = c n :=
        indicator_of_mem (show ω ∈ A n from h0.trans_le zero_le) _
      have hsum : ∑' n, c n = ⊤ := by
        refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
          (one_ne_zero (α := ℝ≥0∞))).symm.le.trans (ENNReal.tsum_le_tsum fun n => ?_))
        exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
      simp only [hall, hsum, add_top, le_top]
    · let x := (Z ω).toReal
      have hZt : Z ω ≠ ⊤ := (h1.trans ENNReal.one_lt_top).ne
      have hx0 : 0 < x := ENNReal.toReal_pos h0 hZt
      have hx1 : x < 1 := by simpa using (ENNReal.toReal_lt_toReal hZt ENNReal.one_ne_top).2 h1
      have hZx : Z ω = ENNReal.ofReal x := (ENNReal.ofReal_toReal hZt).symm
      let n := ⌊-Real.log x⌋₊
      have hn : (n : ℝ) ≤ -Real.log x := Nat.floor_le (neg_nonneg.2 (Real.log_nonpos hx0.le hx1.le))
      have hn' : -Real.log x < n + 1 := Nat.lt_floor_add_one _
      have hmem : ω ∈ A n := by
        change Z ω ≤ _
        rw [hZx]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_log hx0]
        exact Real.exp_le_exp.2 (by linarith)
      refine le_trans ?_ (le_add_left (ENNReal.le_tsum n))
      rw [indicator_of_mem hmem, hZx, ENNReal.ofReal_rpow_of_pos hx0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_def_of_pos hx0]
      exact Real.exp_le_exp.2 (by nlinarith)
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  calc
    _ ≤ ∫⁻ ω, 1 + ∑' n, (A n).indicator (fun _ => c n) ω ∂P := lintegral_mono hpoint
    _ = 1 + ∑' n, c n * P (A n) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_tsum fun n => aemeasurable_const.indicator₀ (hA n)]
      simp_rw [lintegral_indicator_const₀ (hA _)]
    _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (K * Real.exp p * Real.exp (-1) ^ n) := by
      refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
      refine (mul_le_mul_right (ht n) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_left_comm,
        ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 3
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (Real.exp_nonneg _) he).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one (Real.exp_nonneg _) he, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one
          (mul_nonneg (by positivity) (inv_nonneg.2 (sub_pos.2 he).le))]

/-- Variables of mean one with bounded moments of order `s > 1`, whose lower tails satisfy the
quadratic recursion, have inverse moments of every order, with constants which depend only on the
constants of the recursion. -/
theorem exists_rpow_neg_bound_of_recursion {C : ℝ → ℝ} (hC : ∀ q, 0 ≤ C q) (D : ℝ) {s : ℝ}
    (hs : 1 < s) (K : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {J : Type v} (Z : J → Ω → ℝ≥0∞), (∀ j, AEMeasurable (Z j) P) →
      (∀ j, ∫⁻ ω, Z j ω ∂P = 1) → (∀ j, ∫⁻ ω, Z j ω ^ s ∂P ≤ ENNReal.ofReal K) →
      (∀ j q, 0 < q → ∀ m, 0 ≤ m → ∀ u,
        P {ω | Z j ω ≤ ENNReal.ofReal (Real.exp (-(u + m + D)))} ≤
          ENNReal.ofReal (C q * Real.exp (-(q * m))) +
            (⨆ i, P {ω | Z i ω ≤ ENNReal.ofReal (Real.exp (-u))}) ^ 2) →
      ∀ j, ∫⁻ ω, Z j ω ^ (-p) ∂P ≤ ENNReal.ofReal M := by
  let K₁ := max K 1
  have hK₁ : 1 ≤ K₁ := le_max_right _ _
  let ε : ℝ := (1 / (2 * K₁)) ^ s.conjExponent
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (Real.HolderConjugate.conjExponent hs).symm.nonneg
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨T, hT, hdec⟩ := exists_exp_decay_of_recursion (D := D) hC (Real.log 2) hε hε1 (p + 1)
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hM : 0 ≤ T * Real.exp p * (1 - Real.exp (-1))⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 (sub_pos.2 he).le)
  refine ⟨1 + T * Real.exp p * (1 - Real.exp (-1))⁻¹, by linarith,
    fun {Ω} _ P _ J Z hZ h1 hm hrec j => ?_⟩
  let ψ (u : ℝ) : ℝ≥0∞ := ⨆ i, P {ω | Z i ω ≤ ENNReal.ofReal (Real.exp (-u))}
  have hψ1 u : ψ u ≤ 1 := iSup_le fun _ => prob_le_one
  have hψt u : ψ u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hψ1 u)
  have hanti : Antitone fun u => (ψ u).toReal := fun u v huv =>
    ENNReal.toReal_mono (hψt u) (iSup_mono fun i => measure_mono fun ω hω =>
      le_trans (show Z i ω ≤ _ from hω) (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (neg_le_neg huv))))
  have hdecay := hdec (fun u => (ψ u).toReal) hanti (fun _ => ENNReal.toReal_nonneg)
    (fun u => by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hψ1 u))
    (fun q hq m hm' u => by
      have h : ψ (u + m + D) ≤ ENNReal.ofReal (C q * Real.exp (-(q * m))) + ψ u ^ 2 :=
        iSup_le fun i => hrec i q hq m hm' u
      have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.pow_ne_top (hψt u)⟩) h
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hψt u)),
        ENNReal.toReal_ofReal (mul_nonneg (hC q) (Real.exp_nonneg _)), ENNReal.toReal_pow] at h')
    (by
      refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hε1) (iSup_le fun i => ?_)
      rw [Real.exp_neg, Real.exp_log two_pos, ← one_div]
      have h := measure_le_half_le (hZ i) (h1 i) hs hK₁
        ((hm i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h)
  refine lintegral_rpow_neg_le_of_tail (hZ j) hp hT.le fun n => ?_
  refine (le_iSup (fun i => P {ω | Z i ω ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))}) j).trans ?_
  change ψ n ≤ _
  rw [← ENNReal.ofReal_toReal (hψt n)]
  exact ENNReal.ofReal_le_ofReal (hdecay n (Nat.cast_nonneg n))

end MatrixChaos.Spectra
