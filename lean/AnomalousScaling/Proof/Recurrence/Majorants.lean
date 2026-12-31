module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Real-order mixed moments for the recurrence

The fractional part of the exponent gives two finite binomial sums. Bounds
on the mixed moments absorb the binomial coefficients uniformly in the order.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Nat

namespace AnomalousScaling.Proof

private theorem lintegral_rpow_add_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Ω → ℝ≥0∞} (hs : AEMeasurable s μ) (ht : AEMeasurable t μ) {p : ℝ} {a : ℕ} (hap : (a : ℝ) ≤ p) :
    let n := ⌊p - a⌋₊
    let r := p - a - n
    ∫⁻ ω, (s ω + t ω) ^ (p - a) * t ω ^ a ∂μ ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ≥0∞) *
        ((∫⁻ ω, s ω ^ (p - ((k + a : ℕ) : ℝ)) * t ω ^ ((k + a : ℕ) : ℝ) ∂μ) +
          ∫⁻ ω, s ω ^ (p - (((k + a : ℕ) : ℝ) + r)) * t ω ^ (((k + a : ℕ) : ℝ) + r) ∂μ) := by
  dsimp only
  let n := ⌊p - a⌋₊
  let r := p - a - n
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (sub_nonneg.mpr hap))
  have hr1 : r ≤ 1 := by
    have := Nat.lt_floor_add_one (p - a)
    dsimp [n, r] at *
    linarith
  have hpoint (x y : ℝ≥0∞) :
      (x + y) ^ (p - a) * y ^ a ≤
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ≥0∞) *
          (x ^ (p - ((k + a : ℕ) : ℝ)) * y ^ ((k + a : ℕ) : ℝ) +
            x ^ (p - (((k + a : ℕ) : ℝ) + r)) * y ^ (((k + a : ℕ) : ℝ) + r)) := by
    calc
      (x + y) ^ (p - a) * y ^ a = (x + y) ^ n * (x + y) ^ r * y ^ a := by
        rw [← ENNReal.rpow_natCast (x + y) n,
          ← ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg n) hr]
        rw [show (n : ℝ) + r = p - a by dsimp [r]; ring]
      _ ≤ (x + y) ^ n * (x ^ r + y ^ r) * y ^ a := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow x y hr hr1
      _ = _ := by
        rw [add_comm x y, add_pow, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : p - ((k + a : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + r := by
          push_cast [Nat.cast_sub hkn]
          dsimp [r]
          ring
        have h2 : p - (((k + a : ℕ) : ℝ) + r) = ((n - k : ℕ) : ℝ) := by
          rw [sub_add_eq_sub_sub, h1, add_sub_cancel_right]
        rw [h1, h2, Nat.cast_add, ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg (n - k)) hr,
          ENNReal.rpow_add_of_nonneg _ _ (by positivity : 0 ≤ (k : ℝ) + a) hr,
          ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg k) (Nat.cast_nonneg a)]
        simp only [ENNReal.rpow_natCast, mul_add, add_mul]
        ac_rfl
  refine (lintegral_mono fun ω ↦ hpoint (s ω) (t ω)).trans_eq ?_
  rw [lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro k _
    rw [lintegral_const_mul'', lintegral_add_left']
    all_goals fun_prop
  · intro k _
    fun_prop

private noncomputable def momentSeriesTerm (D : ℝ) (k : ℕ) : ℝ :=
  D ^ k * ((k : ℝ) + 5) ^ (((k : ℝ) + 2) / 2) / (k ! : ℝ)

private theorem summable_momentSeriesTerm {D : ℝ} (hD : 0 ≤ D) :
    Summable (momentSeriesTerm D) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have hB : 0 ≤ D * Real.exp 1 * Real.sqrt 6 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * (D * Real.exp 1 * Real.sqrt 6)) ^ 2)
  rw [eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hk5 : 0 < (k : ℝ) + 5 := by positivity
  have hk6 : 0 < (k : ℝ) + 6 := by positivity
  let e : ℝ := ((k : ℝ) + 2) / 2
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hstep : ((k : ℝ) + 6) ^ e ≤ Real.exp 1 * ((k : ℝ) + 5) ^ e := by
    have hexp : ((k : ℝ) + 6) / ((k : ℝ) + 5) ≤ Real.exp (((k : ℝ) + 5)⁻¹) := by
      convert Real.add_one_le_exp (((k : ℝ) + 5)⁻¹) using 1
      field_simp
      ring
    calc
      ((k : ℝ) + 6) ^ e =
          (((k : ℝ) + 6) / ((k : ℝ) + 5)) ^ e * ((k : ℝ) + 5) ^ e := by
        rw [← Real.mul_rpow (by positivity) hk5.le, div_mul_cancel₀ _ hk5.ne']
      _ ≤ Real.exp 1 * ((k : ℝ) + 5) ^ e := by
        gcongr
        refine (Real.rpow_le_rpow (by positivity) hexp he).trans ?_
        rw [← Real.exp_mul, Real.exp_le_exp, mul_comm, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (by dsimp [e]; linarith) hk5.le
  have hsqrt : Real.sqrt ((k : ℝ) + 6) ≤ Real.sqrt 6 * Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbound : D * Real.exp 1 * Real.sqrt ((k : ℝ) + 6) ≤ (1 / 2) * ((k : ℝ) + 1) := by
    have hNs : (2 * (D * Real.exp 1 * Real.sqrt 6)) ^ 2 ≤ (k : ℝ) + 1 :=
      hN.trans ((Nat.cast_le.mpr hk).trans (by linarith))
    have hNroot := Real.sqrt_le_sqrt hNs
    rw [Real.sqrt_sq (by positivity)] at hNroot
    have hle := mul_le_mul_of_nonneg_right hNroot (Real.sqrt_nonneg ((k : ℝ) + 1))
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hk1.le] at hle
    calc
      D * Real.exp 1 * Real.sqrt ((k : ℝ) + 6) ≤
          D * Real.exp 1 * (Real.sqrt 6 * Real.sqrt ((k : ℝ) + 1)) := by gcongr
      _ ≤ _ := by linarith only [hle]
  rw [Real.norm_of_nonneg (by unfold momentSeriesTerm; positivity),
    Real.norm_of_nonneg (by unfold momentSeriesTerm; positivity)]
  unfold momentSeriesTerm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hcast : (k : ℝ) + 1 + 5 = (k : ℝ) + 6 := by ring
  have hexp : ((k : ℝ) + 1 + 2) / 2 = e + 1 / 2 := by
    dsimp [e]
    ring
  rw [hcast, hexp, Real.rpow_add hk6, ← Real.sqrt_eq_rpow, ← div_div,
    ← mul_div_assoc]
  have hf : 0 < (k ! : ℝ) := by positivity
  apply (div_le_div_iff_of_pos_right hf).mpr
  rw [div_le_iff₀ hk1]
  calc
    D ^ k * D * (((k : ℝ) + 6) ^ e * Real.sqrt ((k : ℝ) + 6)) ≤
        D ^ k * D * ((Real.exp 1 * ((k : ℝ) + 5) ^ e) * Real.sqrt ((k : ℝ) + 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep (by positivity)) (by positivity)
    _ = D ^ k * ((k : ℝ) + 5) ^ e * (D * Real.exp 1 * Real.sqrt ((k : ℝ) + 6)) := by ring
    _ ≤ D ^ k * ((k : ℝ) + 5) ^ e * ((1 / 2) * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by change _ = (1 / 2) * (D ^ k * ((k : ℝ) + 5) ^ e) * _; ring

private theorem weighted_choose_bound {D γ p q : ℝ} {a n k : ℕ}
    (hD : 1 ≤ D) (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hsmall : p * Real.sqrt γ ≤ 1)
    (hγp : (p + 5) * γ ≤ 1) (ha : a ≤ 2) (hn : (n : ℝ) ≤ p) (hq : q ≤ p)
    (hqlo : (k : ℝ) + a ≤ q) (hqhi : q ≤ (k : ℝ) + a + 1) :
    (n.choose k : ℝ) * (D * Real.sqrt ((q + 2) * γ)) ^ q ≤
      D ^ 3 * γ ^ ((a : ℝ) / 2) * momentSeriesTerm D k := by
  let u := q - (k : ℝ) - a
  let B := D * Real.sqrt ((q + 2) * γ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hqa : 0 ≤ q := (by positivity : 0 ≤ (k : ℝ) + a).trans hqlo
  have hqγ : (q + 2) * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hq] : q + 2 ≤ p + 5) hγ).trans hγp
  have hBD : B ≤ D := by
    refine mul_le_of_le_one_right (by positivity) ?_
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hqγ
  have hBu : B ^ u ≤ D := (Real.rpow_le_rpow hB hBD hu).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD hu1)
  have hBpow : B ^ (k + a : ℕ) =
      D ^ k * D ^ a * (Real.sqrt γ) ^ k * γ ^ ((a : ℝ) / 2) *
        (q + 2) ^ (((k : ℝ) + a) / 2) := by
    rw [show B = D * (Real.sqrt γ * Real.sqrt (q + 2)) by
      dsimp [B]; rw [Real.sqrt_mul (by positivity)]; ring]
    rw [mul_pow, mul_pow, pow_add D, pow_add (Real.sqrt γ)]
    have hs (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : Real.sqrt x ^ j = x ^ ((j : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1
      ring
    rw [hs γ hγ a, hs (q + 2) (by positivity), Nat.cast_add]
    ring
  have hqk : q + 2 ≤ (k : ℝ) + 5 := by
    have : (a : ℝ) ≤ 2 := by exact_mod_cast ha
    linarith only [hqhi, this]
  have hpr : p ^ k * (Real.sqrt γ) ^ k ≤ 1 := by
    rw [← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ p * Real.sqrt γ) hsmall k
  have hchoose : (n.choose k : ℝ) ≤ p ^ k / (k ! : ℝ) :=
    (Nat.choose_le_pow_div k n).trans (by gcongr)
  have hDpow : D ^ a ≤ D ^ 2 := pow_le_pow_right₀ hD ha
  have hm : (q + 2) ^ (((k : ℝ) + a) / 2) ≤ ((k : ℝ) + 5) ^ (((k : ℝ) + 2) / 2) :=
    (Real.rpow_le_rpow (by positivity) hqk (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by
          have haR : (a : ℝ) ≤ 2 := by exact_mod_cast ha
          linarith only [haR]))
  change (n.choose k : ℝ) * B ^ q ≤ _
  rw [congrArg (fun q' : ℝ ↦ B ^ q') (show q = ((k + a : ℕ) : ℝ) + u by
    dsimp [u]; push_cast; ring),
    Real.rpow_add_of_nonneg hB (Nat.cast_nonneg _) hu, Real.rpow_natCast, hBpow]
  calc
    _ ≤ p ^ k / (k ! : ℝ) *
        (D ^ k * D ^ 2 * (Real.sqrt γ) ^ k * γ ^ ((a : ℝ) / 2) *
          ((k : ℝ) + 5) ^ (((k : ℝ) + 2) / 2) * D) := by
      gcongr
    _ = (p ^ k * (Real.sqrt γ) ^ k) *
        (D ^ 3 * γ ^ ((a : ℝ) / 2) * momentSeriesTerm D k) := by
      unfold momentSeriesTerm
      ring
    _ ≤ _ := mul_le_of_le_one_left (by unfold momentSeriesTerm; positivity) hpr

/-- Uniform real-order bounds for the two majorants in Step 3 of Proposition 4.1.
Use `a = 0` for the full moment and `a = 2` for the second-order weight. -/
private theorem recurrence_mixedMoment_majorant (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {s t : Ω → ℝ≥0∞}, AEMeasurable s μ → AEMeasurable t μ →
      ∀ {γ p : ℝ} {a : ℕ} {S : ℝ≥0∞}, 0 ≤ γ → (a : ℝ) ≤ p → a ≤ 2 →
        p * Real.sqrt γ ≤ 1 → (p + 5) * γ ≤ 1 →
        (∀ q : ℝ, 0 ≤ q → q ≤ p → (∫⁻ ω, s ω ^ (p - q) * t ω ^ q ∂μ) ≤
          ENNReal.ofReal ((D * Real.sqrt ((q + 2) * γ)) ^ q) * S) →
        (∫⁻ ω, (s ω + t ω) ^ (p - a) * t ω ^ a ∂μ) ≤
          ENNReal.ofReal (C * γ ^ ((a : ℝ) / 2)) * S := by
  let H := ∑' k, momentSeriesTerm D k
  have hH : 0 ≤ H := tsum_nonneg fun k ↦ by unfold momentSeriesTerm; positivity
  refine ⟨max 1 (2 * D ^ 3 * H), le_max_left _ _, ?_⟩
  intro Ω _ μ s t hs ht γ p a S hγ hap ha hsmall hγp hm
  let n := ⌊p - a⌋₊
  let r := p - a - n
  have hp := (Nat.cast_nonneg a).trans hap
  have hn := Nat.floor_le (sub_nonneg.mpr hap)
  have hr : 0 ≤ r := sub_nonneg.mpr hn
  have hr1 : r ≤ 1 := by
    have := Nat.lt_floor_add_one (p - a)
    dsimp [n, r] at *
    linarith
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ r) :
      (n.choose k : ℝ≥0∞) *
        (∫⁻ ω, s ω ^ (p - (((k + a : ℕ) : ℝ) + v)) * t ω ^ (((k + a : ℕ) : ℝ) + v) ∂μ) ≤
      ENNReal.ofReal (D ^ 3 * γ ^ ((a : ℝ) / 2) * momentSeriesTerm D k) * S := by
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hknR : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    have hq : (((k + a : ℕ) : ℝ) + v) ≤ p := by
      push_cast
      dsimp [r] at hv1
      linarith only [hknR, hv1]
    have h1 := hm (((k + a : ℕ) : ℝ) + v) (by positivity) hq
    have h2 := weighted_choose_bound (n := n) (k := k) hD hγ hp hsmall hγp ha (by linarith) hq
      (by push_cast; linarith only [hv]) (by push_cast; linarith only [hv1, hr1])
    refine (mul_le_mul' (le_refl (n.choose k : ℝ≥0∞)) h1).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast (n.choose k),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (n.choose k))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) le_rfl
  refine (lintegral_rpow_add_mul_le hs ht hap).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (ENNReal.ofReal (D ^ 3 * γ ^ ((a : ℝ) / 2) * momentSeriesTerm D k) * S +
          ENNReal.ofReal (D ^ 3 * γ ^ ((a : ℝ) / 2) * momentSeriesTerm D k) * S) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_add]
      exact add_le_add (by simpa only [add_zero] using hterm k hk 0 le_rfl hr)
        (hterm k hk r hr le_rfl)
    _ = ENNReal.ofReal (2 * D ^ 3 * γ ^ ((a : ℝ) / 2) *
          ∑ k ∈ Finset.range (n + 1), momentSeriesTerm D k) * S := by
      simp_rw [← add_mul]
      rw [Finset.mul_sum, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← ENNReal.ofReal_add (by unfold momentSeriesTerm; positivity)
          (by unfold momentSeriesTerm; positivity)]
        congr 1
        ring
      · intro k _
        unfold momentSeriesTerm
        positivity
    _ ≤ _ := by
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc
        _ ≤ 2 * D ^ 3 * γ ^ ((a : ℝ) / 2) * H := by
          exact mul_le_mul_of_nonneg_left
            ((summable_momentSeriesTerm (by positivity)).sum_le_tsum _
              (fun k _ ↦ by unfold momentSeriesTerm; positivity)) (by positivity)
        _ = (2 * D ^ 3 * H) * γ ^ ((a : ℝ) / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The order-two and order-zero bounds interpolate all orders strictly between them. -/
private theorem recurrence_mixedMoment_interpolate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Ω → ℝ≥0∞} (hs : AEMeasurable s μ) (ht : AEMeasurable t μ)
    {p q : ℝ} (hp : 2 ≤ p) (hq0 : 0 < q) (hq2 : q < 2) {B : ℝ} (hB : 0 ≤ B)
    {S : ℝ≥0∞} (hzero : (∫⁻ ω, s ω ^ p ∂μ) ≤ S)
    (htwo : (∫⁻ ω, s ω ^ (p - 2) * t ω ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (B ^ 2) * S) :
    (∫⁻ ω, s ω ^ (p - q) * t ω ^ q ∂μ) ≤ ENNReal.ofReal (B ^ q) * S := by
  let θ := q / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ1
  have hH : (θ⁻¹).HolderConjugate ((1 - θ)⁻¹) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · exact (one_lt_inv₀ hθ).mpr hθ1
    · simp
  let A (ω : Ω) := s ω ^ (p - 2) * t ω ^ (2 : ℝ)
  let Z (ω : Ω) := s ω ^ p
  have hA : AEMeasurable A μ := by
    dsimp [A]
    fun_prop
  have hZ : AEMeasurable Z μ := by
    dsimp [Z]
    fun_prop
  have hsplit (ω : Ω) : s ω ^ (p - q) * t ω ^ q =
      A ω ^ θ * Z ω ^ (1 - θ) := by
    dsimp only [A, Z]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _
        (mul_nonneg (sub_nonneg.mpr hp) hθ.le) (mul_nonneg (by linarith) hθ'.le)]
    congr 2 <;> dsimp [θ] <;> ring
  simp_rw [hsplit]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hH
    (f := fun ω ↦ A ω ^ θ) (g := fun ω ↦ Z ω ^ (1 - θ)) (by fun_prop) (by fun_prop)
  have heA (ω : Ω) : (A ω ^ θ) ^ θ⁻¹ = A ω := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one]
  have heZ (ω : Ω) : (Z ω ^ (1 - θ)) ^ (1 - θ)⁻¹ = Z ω := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ'.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, heA, heZ, one_div, inv_inv] at h
  refine h.trans ((calc
    _ ≤ (ENNReal.ofReal (B ^ 2) * S) ^ θ * S ^ (1 - θ) := by
      exact mul_le_mul' (ENNReal.rpow_le_rpow htwo hθ.le) (ENNReal.rpow_le_rpow hzero hθ'.le)
    _ = _ := ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ hθ.le hθ'.le, add_sub_cancel, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) hθ.le,
    ← Real.rpow_natCast_mul hB]
  congr 3
  push_cast
  dsimp [θ]
  ring

/-- The order-zero and orders at least two suffice for both Step 3 majorants. -/
theorem recurrence_majorants_from_mixed (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {s t : Ω → ℝ≥0∞}, AEMeasurable s μ → AEMeasurable t μ →
      ∀ {γ p : ℝ} {S : ℝ≥0∞}, 0 ≤ γ → 2 ≤ p →
        p * Real.sqrt γ ≤ 1 → (p + 5) * γ ≤ 1 →
        (∫⁻ ω, s ω ^ p ∂μ) ≤ S →
        (∀ q : ℝ, 2 ≤ q → q ≤ p → (∫⁻ ω, s ω ^ (p - q) * t ω ^ q ∂μ) ≤
          ENNReal.ofReal ((D * Real.sqrt (q * γ)) ^ q) * S) →
        (∫⁻ ω, (s ω + t ω) ^ p ∂μ) ≤ ENNReal.ofReal C * S ∧
        (∫⁻ ω, (s ω + t ω) ^ (p - 2) * t ω ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (C * γ) * S := by
  obtain ⟨C, hC, hMain⟩ := recurrence_mixedMoment_majorant D hD
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ s t hs ht γ p S hγ hp hsmall hγp hz hmix
  have hm (q : ℝ) (hq0 : 0 ≤ q) (hqp : q ≤ p) :
      (∫⁻ ω, s ω ^ (p - q) * t ω ^ q ∂μ) ≤ ENNReal.ofReal ((D * Real.sqrt ((q + 2) * γ)) ^ q) * S := by
    rcases eq_or_lt_of_le hq0 with rfl | hq'
    · simpa only [sub_zero, Real.rpow_zero, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul] using hz
    rcases lt_or_ge q 2 with hq | hq
    · have hB : 0 ≤ D * Real.sqrt (2 * γ) := by positivity
      have hh := recurrence_mixedMoment_interpolate hs ht hp hq' hq hB hz
        (by simpa only [Real.rpow_two] using hmix 2 le_rfl hp)
      refine hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hB ?_ hq0)) le_rfl)
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hγ
    · refine (hmix q hq hqp).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hγ))
          (by positivity)) hq0
  have h₀ := hMain hs ht (a := 0) hγ (by norm_num; linarith) (by decide) hsmall hγp hm
  have h₂ := hMain hs ht (a := 2) hγ (by exact_mod_cast hp) le_rfl hsmall hγp hm
  refine ⟨by simpa using h₀, ?_⟩
  simp_rw [show ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ (2 : ℕ) from fun x ↦ by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast x 2]
  norm_num [Real.rpow_one] at h₂
  exact h₂

end AnomalousScaling.Proof
