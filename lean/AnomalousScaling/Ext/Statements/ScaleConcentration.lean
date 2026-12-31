module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Algsuperdiff.Section4.Probability.ScalesConcentration.Statement
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concentration for scales with the printed threshold

AZ Lemma `l.pre.homog`(i): ABK26 Proposition D.1, (D.3), exactly as printed. The array is indexed by
`ℤ × ℤ`, the window `{m₀, …, m₀ + m}` is arbitrary (also `m < r`), the independence is the one of
the column sets at distance at least `r`, the threshold is `6 s⁻¹ C^{1/p} θ^{-1/p}` with a universal
constant `C`, and the row sums are taken in `[0, ∞]`.

The proof follows ABK26. The factor `6 = 2 · 3` needs the sharp geometric sum
`∑_{ℓ ∈ ℤ} 3^{-s|ℓ|/2} ≤ 4/s`. For `r ≤ m` the exponential moment bound is the library theorem
`count_chernoff_bound`. For `m < r` the right side of (D.3) is at least `e^{-p/16}`, and the first
moment of the number of exceedances is enough.
-/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Section4.Probability.ScalesConcentration
open scoped ENNReal

namespace AnomalousScaling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℤ → ℤ → Ω → ℝ} {r : ℕ}

private theorem exp_le_three : Real.exp (13 / 12) ≤ 3 := by
  have h1 : Real.exp 1 ^ 13 ≤ 3 ^ 12 :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 13).trans (by norm_num)
  have h2 : Real.exp (13 / 12) ^ 12 = Real.exp 1 ^ 13 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  exact le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by norm_num) (h2 ▸ h1)

private theorem three_rpow_neg_le_div {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    (3 : ℝ) ^ (-t) ≤ (2 - t) / (2 + t) := by
  set x := 13 / 12 * t with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : 1 + x + x ^ 2 / 2 ≤ (3 : ℝ) ^ t := by
    refine (Real.quadratic_le_exp_of_nonneg hx0).trans ?_
    rw [hx, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le exp_le_three ht.le
  have h2 : 2 + t ≤ (2 - t) * (1 + x + x ^ 2 / 2) := by
    have h3 : (2 - t) * (1 + x + x ^ 2 / 2) - (2 + t) =
        t * (1 / 6 + 13 / 144 * t - 169 / 288 * t ^ 2) := by rw [hx]; ring
    have h4 : t ^ 2 ≤ 1 / 2 * t := by rw [sq]; exact mul_le_mul_of_nonneg_right ht1 ht.le
    have h5 : 0 ≤ 1 / 6 + 13 / 144 * t - 169 / 288 * t ^ 2 := by linarith
    linarith [mul_nonneg ht.le h5]
  rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (div_pos (by linarith)
    (by linarith)), inv_div, div_le_iff₀ (by linarith)]
  exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (mul_comm _ _))

/-- The sharp geometric sum: `∑_{j ∈ ℤ} 3^{-(s/2)|k-j|} ≤ 4/s` for `s ∈ (0, 1]`. -/
private theorem tsum_wt_half_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (k : ℤ) :
    ∑' j : ℤ, wt (s / 2) k j ≤ 4 / s := by
  set q : ℝ := (3 : ℝ) ^ (-(s / 2)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ (2 - s / 2) / (2 + s / 2) := three_rpow_neg_le_div (by linarith) (by linarith)
  have hq1 : q < 1 := hqle.trans_lt ((div_lt_one (by linarith)).2 (by linarith))
  have hsum : ∑' j : ℤ, wt (s / 2) k j = ∑' l : ℤ, q ^ l.natAbs := by
    rw [← (Equiv.subLeft k).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [Equiv.subLeft_apply, wt, idist_eq, sub_sub_cancel, hq,
      ← Real.rpow_mul_natCast (by norm_num), neg_mul]
  rw [hsum, tsum_int_pow_natAbs hq0 hq1, div_le_div_iff₀ (by linarith) hs]
  rw [le_div_iff₀ (by linarith)] at hqle
  linarith

omit [MeasurableSpace Ω] in
/-- Step 1: a large row sum has a large entry. -/
private theorem exists_thr_lt {s lam : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hlam : 0 ≤ lam) {k : ℤ}
    {ω : Ω} (h : ENNReal.ofReal (2 * lam / s) < ∑' j : ℤ, ENNReal.ofReal (wt s k j * X k j ω)) :
    ∃ j, thr s lam k j < X k j ω := by
  by_contra! hall
  refine h.not_ge ((ENNReal.tsum_le_tsum fun j ↦
    ENNReal.ofReal_le_ofReal (wt_mul_le_of_bound X k j ω (hall j))).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (by linarith) (wt_nonneg _ _ _))
    ((summable_wt_half hs hs1 k).mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (tsum_wt_half_le hs hs1 k)
    (by linarith)).trans_eq ?_)
  ring

omit [MeasurableSpace Ω] in
/-- Step 1, summed over the rows of the window. -/
private theorem sum_indicator_le_tsum_Zcount {s lam : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (m : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Icc (0 : ℤ) m, {ω | ENNReal.ofReal (2 * lam / s) <
        ∑' j : ℤ, ENNReal.ofReal (wt s k j * X k j ω)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      ∑' j : ℤ, (Zcount X s lam m j ω : ℝ≥0∞) := by
  classical
  simp only [zcount_cast_eq]
  rw [← tsum_finsetSum_swap]
  refine Finset.sum_le_sum fun k _ ↦ Set.indicator_apply_le' (fun hk ↦ ?_) fun _ ↦ zero_le
  obtain ⟨j, hj⟩ := exists_thr_lt hs hs1 hlam hk
  refine le_trans ?_ (ENNReal.le_tsum j)
  rw [ite_eq_left hj]

private theorem six_le_Cstar : 6 ≤ Cstar := by
  have h1 : ∀ c : ℝ, 0 < c → 1 ≤ (1 - (3 : ℝ) ^ (-c))⁻¹ := fun c hc ↦
    (one_le_inv₀ (one_sub_rpow_pos hc)).2 (by linarith [Real.rpow_pos_of_pos three_pos (-c)])
  have h2 : 4 ≤ C₂ := by
    rw [C₂, div_eq_mul_inv]
    linarith [h1 (1 / 2) (by norm_num)]
  have h3 : 8 ≤ C₃ := by
    rw [C₃]
    have := mul_le_mul (h1 (1 / 8) (by norm_num)) h2 (by norm_num)
      (zero_le_one.trans (h1 (1 / 8) (by norm_num)))
    linarith
  have hl := log_three_lt_two
  have hl0 : 0 < Real.log 3 := zero_lt_one.trans log_three_gt_one
  rw [Cstar, C₆, C₅, le_div_iff₀ hl0]
  linarith

/-- One entry exceeds its threshold with small probability. -/
private theorem measure_thr_lt_le {p s θ : ℝ} (hp : 1 ≤ p) (hsp : 1 ≤ s * p) (hθ : 0 < θ)
    (hX : ∀ k j, Measurable (X k j))
    (hmom : ∀ k j, ∫⁻ ω, ENNReal.ofReal (X k j ω ^ p) ∂P ≤ 1) (k j : ℤ) :
    P {ω | thr s (3 * Cstar ^ (1 / p) * θ ^ (-1 / p)) k j < X k j ω} ≤
      ENNReal.ofReal ((2 / 3) ^ p * (θ / Cstar) * wt (1 / 2) k j) := by
  have hp0 : 0 < p := by linarith
  have hC := Cstar_pos
  set lam := 3 * Cstar ^ (1 / p) * θ ^ (-1 / p) with hlam
  have hlam0 : 0 < lam := by positivity
  have hthr : 0 < thr s lam k j := by unfold thr; positivity
  refine (column_markov (hX k j) (hmom k j) hp0 hthr).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd : 0 ≤ idist k j := abs_nonneg _
  have h1 : (lam / 2) ^ (-p) = (2 / 3) ^ p * (θ / Cstar) := by
    rw [← three_div_lam_rpow hC hθ hp0, ← hlam, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [thr, Real.mul_rpow (by positivity) (by positivity), h1, ← Real.rpow_mul (by norm_num), wt]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by positivity)
  have := mul_le_mul_of_nonneg_right hsp hd
  linarith

/-- The count bound for the windows shorter than `r`, from the first moment. -/
private theorem count_bound_of_lt {p s θ : ℝ} (hp : 1 ≤ p) (hs1 : s ≤ 1)
    (hsp : 1 ≤ s * p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hX : ∀ k j, Measurable (X k j))
    (hmom : ∀ k j, ∫⁻ ω, ENNReal.ofReal (X k j ω ^ p) ∂P ≤ 1) {m : ℕ} (hmr : m < r) :
    P {ω | ENNReal.ofReal (θ * (m + 1)) <
        ∑' j : ℤ, (Zcount X s (3 * Cstar ^ (1 / p) * θ ^ (-1 / p)) m j ω : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-(s * p * θ) / (16 * r) * (m + 1))) := by
  classical
  have hp0 : 0 < p := by linarith
  have hC := Cstar_pos
  set lam := 3 * Cstar ^ (1 / p) * θ ^ (-1 / p)
  set K : ℝ := (2 / 3) ^ p * (θ / Cstar) with hK
  have hK0 : 0 ≤ K := by positivity
  have hset : ∀ k j, MeasurableSet {ω | thr s lam k j < X k j ω} := fun k j ↦
    measurableSet_lt measurable_const (hX k j)
  have hrow : ∀ k : ℤ, ∑' j : ℤ, P {ω | thr s lam k j < X k j ω} ≤ ENNReal.ofReal (K * 6) := by
    intro k
    refine (ENNReal.tsum_le_tsum fun j ↦ measure_thr_lt_le hp hsp hθ hX hmom k j).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hK0 (wt_nonneg _ _ _))
      ((summable_wt_half one_pos le_rfl k).mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0)
    simpa using sum_wt_half_le one_pos le_rfl k
  have hE : ∫⁻ ω, ∑' j : ℤ, (Zcount X s lam m j ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((m + 1) * (K * 6)) := by
    have hind : ∀ k j ω, (if thr s lam k j < X k j ω then (1 : ℝ≥0∞) else 0) =
        {ω | thr s lam k j < X k j ω}.indicator 1 ω := fun k j ω ↦ by
      simp [Set.indicator_apply]
    simp only [zcount_cast_eq, ← tsum_finsetSum_swap, hind]
    rw [lintegral_finsetSum _ fun k _ ↦ Measurable.tsum fun j ↦
      (measurable_one.indicator (hset k j))]
    have hk : ∀ k ∈ Finset.Icc (0 : ℤ) m,
        ∫⁻ ω, ∑' j : ℤ, {ω | thr s lam k j < X k j ω}.indicator 1 ω ∂P ≤
          ENNReal.ofReal (K * 6) := fun k _ ↦ by
      rw [lintegral_tsum fun j ↦ (measurable_one.indicator (hset k j)).aemeasurable]
      simp only [lintegral_indicator_one (hset k _)]
      exact hrow k
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
      show ((m : ℤ) + 1 - 0).toNat = m + 1 by omega, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ]
  have hA : 0 < θ * (m + 1) := by positivity
  have hmeas : Measurable fun ω ↦ ∑' j : ℤ, (Zcount X s lam m j ω : ℝ≥0∞) :=
    Measurable.tsum fun j ↦ (measurable_of_countable _).comp (measurable_Zcount hX lam m j)
  refine (measure_mono (t := {ω | ENNReal.ofReal (θ * (m + 1)) ≤
      ∑' j : ℤ, (Zcount X s lam m j ω : ℝ≥0∞)}) fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le).trans
    ((meas_ge_le_lintegral_div hmeas.aemeasurable (by simpa using hA)
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right hE _).trans ?_))
  rw [← ENNReal.ofReal_div_of_pos hA]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (m + 1) * (K * 6) / (θ * (m + 1)) = (2 / 3) ^ p * (6 / Cstar) := by
    rw [hK]
    field_simp
  have h2 : (2 / 3 : ℝ) ^ p ≤ Real.exp (-p / 16) := by
    rw [show -p / 16 = -1 / 16 * p by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]) hp0.le
  have h3 : s * p * θ / (16 * r) * (m + 1) ≤ p / 16 := by
    have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le m).trans_lt hmr
    have hmr' : (m : ℝ) + 1 ≤ r := by exact_mod_cast hmr
    have h4 : s * p * θ ≤ p := by
      calc s * p * θ ≤ 1 * p * 1 := by gcongr
        _ = p := by ring
    calc s * p * θ / (16 * r) * (m + 1) ≤ p / (16 * r) * r := by gcongr
      _ = p / 16 := by field_simp
  rw [h1]
  calc (2 / 3 : ℝ) ^ p * (6 / Cstar) ≤ (2 / 3 : ℝ) ^ p * 1 := by
        gcongr
        exact (div_le_one hC).2 six_le_Cstar
    _ ≤ Real.exp (-p / 16) := by rwa [mul_one]
    _ ≤ _ := Real.exp_le_exp.2 (by rw [neg_div, neg_div, neg_mul]; exact neg_le_neg h3)

/-- Columns at distance at least `r` are independent, so the columns of one residue class modulo
`r` are mutually independent. -/
private theorem columnsIndep_of_dist [IsProbabilityMeasure P]
    (hind : ∀ I J : Set ℤ, (∀ i ∈ I, ∀ j ∈ J, (r : ℤ) ≤ |i - j|) →
      IndepFun (fun ω (a : ℤ × I) ↦ X a.1 a.2 ω) (fun ω (a : ℤ × J) ↦ X a.1 a.2 ω) P) :
    ColumnsIndep P X r := by
  classical
  intro b
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A
  induction S using Finset.induction with
  | empty => simp
  | insert a S haS ih =>
    intro hA
    set I : Set ℤ := {a * r + b}
    set J : Set ℤ := (fun j : ℤ ↦ j * r + b) '' S
    have hIJ : ∀ i ∈ I, ∀ j ∈ J, (r : ℤ) ≤ |i - j| := by
      rintro _ rfl _ ⟨j, hj, rfl⟩
      have hne : a - j ≠ 0 := sub_ne_zero.2 fun h ↦ haS (h ▸ hj)
      rw [show a * r + b - (j * r + b) = (a - j) * (r : ℤ) by ring, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hne)
    have hJ : ∀ j : S, (j : ℤ) * r + b ∈ J := fun j ↦ ⟨j, j.2, rfl⟩
    have h := (hind I J hIJ).measure_inter_preimage_eq_mul
      ((fun f k ↦ f (k, ⟨a * r + b, rfl⟩)) ⁻¹' A a)
      (⋂ j : S, (fun f k ↦ f (k, ⟨j * r + b, hJ j⟩)) ⁻¹' A j)
      ((Measurable.of_eval fun k ↦ measurable_pi_apply _) (hA a (Finset.mem_insert_self _ _)))
      (MeasurableSet.iInter fun j ↦ (Measurable.of_eval fun k ↦ measurable_pi_apply _)
        (hA j (Finset.mem_insert_of_mem j.2)))
    have hset : (fun ω (a : ℤ × J) ↦ X a.1 a.2 ω) ⁻¹'
        (⋂ j : S, (fun f k ↦ f (k, ⟨j * r + b, hJ j⟩)) ⁻¹' A j) =
        ⋂ j ∈ S, (fun ω k ↦ X k (j * r + b) ω) ⁻¹' A j := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, Subtype.forall]
    rw [hset] at h
    rw [Finset.set_biInter_insert, Finset.prod_insert haS,
      ← ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)]
    exact h

/-- **ABK26 Proposition D.1, (D.3).** There is a universal constant `C > 0` with the following
property. Let `p ∈ [1, ∞)`, `r ∈ ℕ` with `r ≥ 1`, `s ∈ [1/p, 1]`, and let `X_{k,j}`, `k, j ∈ ℤ`, be
nonnegative random variables with `𝔼[X_{k,j}^p] ≤ 1`, such that the columns with indices in `I` and
those with indices in `J` are independent whenever `dist(I, J) ≥ r`. Then for every `m₀ ∈ ℤ`,
`m ∈ ℕ₀` and `θ ∈ (0, 1]`,
`ℙ[(m+1)⁻¹ ∑_{k=m₀}^{m₀+m} 𝟙{∑_j 3^{-s|k-j|} X_{k,j} > 6 s⁻¹ C^{1/p} θ^{-1/p}} > θ]
  ≤ exp(-spθ(m+1)/(16r))`.
The moments are Lebesgue integrals and the row sums are taken in `[0, ∞]`. -/
theorem exists_concentration_for_scales :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (p : ℝ) (r : ℕ) (s : ℝ), 1 ≤ p → 1 ≤ r → 1 / p ≤ s → s ≤ 1 →
      ∀ X : ℤ → ℤ → Ω → ℝ, (∀ k j, Measurable (X k j)) → (∀ k j ω, 0 ≤ X k j ω) →
        (∀ k j, ∫⁻ ω, ENNReal.ofReal (X k j ω ^ p) ∂P ≤ 1) →
        (∀ I J : Set ℤ, (∀ i ∈ I, ∀ j ∈ J, (r : ℤ) ≤ |i - j|) →
          IndepFun (fun ω (a : ℤ × I) ↦ X a.1 a.2 ω) (fun ω (a : ℤ × J) ↦ X a.1 a.2 ω) P) →
      ∀ (m₀ : ℤ) (m : ℕ) (θ : ℝ), 0 < θ → θ ≤ 1 →
        P {ω | θ < 1 / ((m : ℝ) + 1) * ∑ k ∈ Finset.Icc m₀ (m₀ + m),
            {ω | ENNReal.ofReal (6 * s⁻¹ * C ^ (1 / p) * θ ^ (-1 / p)) <
              ∑' j : ℤ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * |(k : ℝ) - j|)) * X k j ω)}.indicator
              (fun _ ↦ (1 : ℝ)) ω} ≤
          ENNReal.ofReal (Real.exp (-(s * p * θ / (16 * r) * (m + 1)))) := by
  refine ⟨Cstar, Cstar_pos, ?_⟩
  intro Ω _ P _ p r s hp hr hps hs1 X hX _ hmom hind m₀ m θ hθ hθ1
  have hp0 : 0 < p := by linarith
  have hs : 0 < s := (by positivity : 0 < 1 / p).trans_le hps
  have hsp : 1 ≤ s * p := (div_le_iff₀ hp0).1 hps
  have hC := Cstar_pos
  -- the shifted array
  set Y : ℤ → ℤ → Ω → ℝ := fun k j ↦ X (k + m₀) (j + m₀) with hY
  have hYind : ColumnsIndep P Y r := fun b ↦ by
    refine ((columnsIndep_of_dist hind (b + m₀)).comp (fun _ f k ↦ f (k + m₀))
      fun _ ↦ Measurable.of_eval fun k ↦ measurable_pi_apply _).congr fun j ↦ .of_forall fun ω ↦ ?_
    funext k
    simp [hY, add_assoc]
  set lam := 3 * Cstar ^ (1 / p) * θ ^ (-1 / p) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hcount : P {ω | ENNReal.ofReal (θ * (m + 1)) <
      ∑' j : ℤ, (Zcount Y s lam m j ω : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-(s * p * θ) / (16 * r) * (m + 1))) := by
    rcases le_or_gt r m with hrm | hmr
    · exact count_chernoff_bound hp hs hs1 hsp hr (fun _ _ ↦ hX _ _) (fun _ _ ↦ hmom _ _) hYind m θ
        (by exact_mod_cast hrm) hθ
    · exact count_bound_of_lt hp hs1 hsp hθ hθ1 (fun _ _ ↦ hX _ _) (fun _ _ ↦ hmom _ _) hmr
  rw [show -(s * p * θ / (16 * r) * ((m : ℝ) + 1)) = -(s * p * θ) / (16 * r) * (m + 1) by ring]
  refine (measure_mono fun ω hω ↦ ?_).trans hcount
  refine lt_of_lt_of_le ?_ (sum_indicator_le_tsum_Zcount hs hs1 hlam0 m ω)
  have hsum : ∑ k ∈ Finset.Icc m₀ (m₀ + m),
      {ω | ENNReal.ofReal (6 * s⁻¹ * Cstar ^ (1 / p) * θ ^ (-1 / p)) <
        ∑' j : ℤ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * |(k : ℝ) - j|)) * X k j ω)}.indicator
        (fun _ ↦ (1 : ℝ)) ω =
      ∑ k ∈ Finset.Icc (0 : ℤ) m, {ω | ENNReal.ofReal (2 * lam / s) <
        ∑' j : ℤ, ENNReal.ofReal (wt s k j * Y k j ω)}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    refine (Finset.sum_bij (fun k _ ↦ k + m₀) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun k hk ↦ ⟨k - m₀, ?_, sub_add_cancel _ _⟩) fun k _ ↦ ?_).symm
    · rw [Finset.mem_Icc] at hk ⊢
      omega
    · rw [Finset.mem_Icc] at hk ⊢
      omega
    · have h1 : 2 * lam / s = 6 * s⁻¹ * Cstar ^ (1 / p) * θ ^ (-1 / p) := by rw [hlam]; ring
      have h2 : ∀ ω, ∑' j : ℤ, ENNReal.ofReal (wt s k j * Y k j ω) = ∑' j : ℤ,
          ENNReal.ofReal ((3 : ℝ) ^ (-(s * |((k + m₀ : ℤ) : ℝ) - j|)) * X (k + m₀) j ω) := by
        intro ω
        rw [← (Equiv.addRight m₀).tsum_eq fun j : ℤ ↦
          ENNReal.ofReal ((3 : ℝ) ^ (-(s * |((k + m₀ : ℤ) : ℝ) - j|)) * X (k + m₀) j ω)]
        refine tsum_congr fun j ↦ ?_
        rw [Equiv.coe_addRight, wt, idist]
        push_cast
        rw [add_sub_add_right_eq_sub]
      simp only [h1, h2]
  change θ < _ at hω
  rw [one_div, lt_inv_mul_iff₀ (by positivity), mul_comm, hsum] at hω
  have hcast : ∀ E : Set Ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
      ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω) := fun E ↦ by
    by_cases hE : ω ∈ E <;> simp [hE]
  simp only [hcast]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hω

end AnomalousScaling
