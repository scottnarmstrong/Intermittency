module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.annulusError
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import QuenchedIntermittency.Ext.Upd.Annulus.AnnularAnalytic
import QuenchedIntermittency.Ext.Upd.Annulus.AnnularSeries
import QuenchedIntermittency.Ext.Upd.Annulus.AnnulusUnion
import QuenchedIntermittency.Ext.Upd.Annulus.CellTail
import QuenchedIntermittency.Ext.Upd.Annulus.Law

/-! # Annular tails from cell tails

The proof of Lemma 10.6(i) for a general rate in the cell tail. Steps A5 and C2(ii) of
`sections/13-bshells.tex` use it with a fixed depth and with a depth quadratic in the threshold.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The part of the annular sum where the thresholds exceed the fixed level `ε`. The sum starts at
the first such layer, and its count of cells is a power of the inverse intensity. -/
private theorem annular_high_sum (d : ℕ) (hd : 1 ≤ d) {A c₆ ε : ℝ} (hA : 1 ≤ A) (hc₆ : 0 < c₆)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ T C c₇ : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 < c₇ ∧ c₇ ≤ 1 ∧ ∀ {γ K : ℝ}, 0 < γ → γ ≤ 1 → T ≤ K →
      ∀ b : ℕ → ℝ≥0∞, ∀ N : ℕ,
        let u (i : ℕ) := (1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))) * (3 : ℝ) ^ ((i : ℝ) / 128) * K *
          Real.sqrt γ
        (N = 0 ∨ ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ N ≤
          3 * (1 - (3 : ℝ) ^ (-(1 / 128 : ℝ)))⁻¹ / γ) → (∀ i, N ≤ i → ε < u i) →
        (∀ i, N ≤ i → b i ≤ ENNReal.ofReal (A * Real.exp (-(c₆ * (u i) ^ 2 / γ)) +
          A * Real.exp (-(c₆ * (u i) ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ))))) →
        (∑' i : ℕ, (3 : ℝ≥0∞) ^ (d * (i + N + 2)) * b (i + N)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₇ / γ))) := by
  obtain ⟨C₈, C₁₀, c₄, c₅', c₇, hC₈, hC₁₀, hc₄, hc₄₁, hc₅', -, hc₇, hc₇₁, -, hsum⟩ :=
    annular_cell_series d hd (C₇ := 1) hA le_rfl one_pos one_pos hc₆ hε hε₁
  let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
  have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have ha₁ : a ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by norm_num) _)
  let p := (3 : ℝ) ^ (1 / 256 : ℝ)
  let m := 256 * d
  let c₈ := min (c₄ * ε ^ 2) c₇
  have hc₈ : 0 < c₈ := lt_min (by positivity) hc₇
  let c := c₈ / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  let R := max 1 ((3 * a⁻¹) ^ m * (m.factorial : ℝ) * c⁻¹ ^ m)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨C₈, R * (2 * C₁₀), c, hC₈, one_le_mul_of_one_le_of_one_le hR (by linarith only [hC₁₀]), hc,
    ?_, ?_⟩
  · dsimp only [c]
    linarith only [(min_le_right (c₄ * ε ^ 2) c₇).trans hc₇₁, hc₈]
  intro γ K hγ hγ₁ hK b N u hN hhigh hb
  let K' := (3 : ℝ) ^ ((N : ℝ) / 128) * K
  have hpow : 1 ≤ (3 : ℝ) ^ ((N : ℝ) / 128) := Real.one_le_rpow (by norm_num) (by positivity)
  have hK₀ : 0 < K := zero_lt_one.trans_le (hC₈.trans hK)
  have hK' : C₈ * 1 ≤ K' := by
    rw [mul_one]
    exact hK.trans (le_mul_of_one_le_left hK₀.le hpow)
  have hshift (i : ℕ) : a * (3 : ℝ) ^ ((i : ℝ) / 128) * K' * Real.sqrt γ = u (i + N) := by
    dsimp only [u, K']
    have : (3 : ℝ) ^ (((i + N : ℕ) : ℝ) / 128) =
        (3 : ℝ) ^ ((i : ℝ) / 128) * (3 : ℝ) ^ ((N : ℝ) / 128) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  have hseries := hsum hγ hγ₁ le_rfl hK' (fun i ↦ b (i + N))
    (fun i _ hi ↦ absurd (hhigh (i + N) (Nat.le_add_left _ _))
      (not_lt.2 ((hshift i).symm.trans_le hi)))
    (fun i _ ↦ by
      have h := hb (i + N) (Nat.le_add_left _ _)
      rw [← hshift i] at h
      exact h)
  have hKγ : ε ^ 2 / γ ≤ K' ^ 2 := by
    have h₀ : ε < K' * Real.sqrt γ := by
      have h := hhigh N le_rfl
      rw [show N = 0 + N by omega, ← hshift 0] at h
      refine h.trans_le (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg γ))
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      exact mul_le_of_le_one_left (by positivity) ha₁
    have h := pow_le_pow_left₀ hε.le h₀.le 2
    rw [mul_pow, Real.sq_sqrt hγ.le] at h
    exact (div_le_iff₀ hγ).2 h
  have h₁ : c₈ / γ ≤ c₄ * K' ^ 2 * (3 : ℝ) ^ (c₅' * K' / 1) := by
    have hp : 1 ≤ (3 : ℝ) ^ (c₅' * K' / 1) := Real.one_le_rpow (by norm_num) (by positivity)
    calc
      _ ≤ c₄ * ε ^ 2 / γ := div_le_div_of_nonneg_right (min_le_left _ _) hγ.le
      _ = c₄ * (ε ^ 2 / γ) := mul_div_assoc _ _ _
      _ ≤ c₄ * K' ^ 2 := mul_le_mul_of_nonneg_left hKγ hc₄.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  have h₂ : c₈ / γ ≤ c₇ / γ := div_le_div_of_nonneg_right (min_le_right _ _) hγ.le
  have hseries' : (∑' i : ℕ, (3 : ℝ≥0∞) ^ (d * (i + 2)) * b (i + N)) ≤
      ENNReal.ofReal (2 * C₁₀ * Real.exp (-(c₈ / γ))) := by
    refine hseries.trans (ENNReal.ofReal_le_ofReal ?_)
    have e₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h₁)) (zero_le_one.trans hC₁₀)
    have e₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h₂)) (zero_le_one.trans hC₁₀)
    linarith only [e₁, e₂]
  have hcount : ((3 : ℝ) ^ (d * N)) * Real.exp (-(c₈ / γ)) ≤ R * Real.exp (-(c / γ)) := by
    have he : Real.exp (-(c₈ / γ)) = Real.exp (-(c / γ)) * Real.exp (-(c / γ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [c]
      ring
    rw [he, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rcases hN with hN | hN
    · subst hN
      rw [mul_zero, pow_zero, one_mul]
      exact (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))).trans hR
    · have h3 : (3 : ℝ) ^ (d * N) = (p ^ N) ^ m := by
        have : p ^ 256 = 3 := by
          dsimp only [p]
          rw [← Real.rpow_mul_natCast (by norm_num)]
          norm_num
        rw [← this, ← pow_mul, ← pow_mul]
        congr 1
        dsimp only [m]
        ring
      have hexp := Prelim.homog_exp_neg_inv_le hc hγ m
      rw [← div_eq_mul_inv] at hexp
      rw [h3]
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hN m) hexp (Real.exp_pos _).le
        (by positivity)).trans (le_trans (le_of_eq ?_) (le_max_right _ _))
      rw [mul_left_comm, mul_pow c⁻¹, div_pow]
      have hγm : γ ^ m ≠ 0 := (pow_pos hγ m).ne'
      calc
        _ = (m.factorial : ℝ) * ((3 * a⁻¹) ^ m * c⁻¹ ^ m * (γ ^ m / γ ^ m)) := by ring
        _ = _ := by rw [div_self hγm]; ring
  have hterm (i : ℕ) : (3 : ℝ≥0∞) ^ (d * (i + N + 2)) * b (i + N) =
      (3 : ℝ≥0∞) ^ (d * N) * ((3 : ℝ≥0∞) ^ (d * (i + 2)) * b (i + N)) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    ring
  simp_rw [hterm, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hseries' _).trans ?_
  rw [show (3 : ℝ≥0∞) ^ (d * N) = ENNReal.ofReal ((3 : ℝ) ^ (d * N)) by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 2 * C₁₀ * ((3 : ℝ) ^ (d * N) * Real.exp (-(c₈ / γ))) := by ring
    _ ≤ 2 * C₁₀ * (R * Real.exp (-(c / γ))) := by gcongr
    _ = _ := by ring

/-- The annular sum of cell tails with a general rate `X` at the first layer and a general
constant `c₅` in the remainder. Only the range of the intensity depends on `c₅`. -/
theorem annular_sum_general_rate (d : ℕ) (hd : 1 ≤ d) {A c₆ ε : ℝ} (hA : 1 ≤ A) (hc₆ : 0 < c₆)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ T C c₇ : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 < c₇ ∧ c₇ ≤ 1 ∧ ∀ c₅ : ℝ, 0 < c₅ → ∃ g : ℝ, 0 < g ∧
      ∀ {γ K X : ℝ}, 0 < γ → γ ≤ g → T ≤ K → T ≤ X → ∀ b : ℕ → ℝ≥0∞,
        let u (i : ℕ) := (1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))) * (3 : ℝ) ^ ((i : ℝ) / 128) * K *
          Real.sqrt γ
        (∀ i, u i ≤ ε → b i ≤ ENNReal.ofReal
          (A * Real.exp (-(X * ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ i)) + A * Real.exp (-(c₅ / γ)))) →
        (∀ i, ε < u i → b i ≤ ENNReal.ofReal (A * Real.exp (-(c₆ * (u i) ^ 2 / γ)) +
          A * Real.exp (-(c₆ * (u i) ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ))))) →
        (∑' i : ℕ, (3 : ℝ≥0∞) ^ (d * (i + 2)) * b i) ≤ ENNReal.ofReal
          (C * Real.exp (-X) + C * Real.exp (-(min c₇ (c₅ / 4) / γ))) := by
  obtain ⟨T₀, C₀, c₇, hT₀, hC₀, hc₇, hc₇₁, hhigh⟩ := annular_high_sum d hd hA hc₆ hε hε₁
  let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
  have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let p := (3 : ℝ) ^ (1 / 256 : ℝ)
  let G := (3 : ℝ) ^ d
  have hp : 1 < p := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hlogp : 0 < Real.log p := Real.log_pos hp
  let T := max T₀ (Real.log (2 * G) / Real.log p)
  let m := 256 * (d + 1)
  have hm : G ≤ p ^ m / 2 := by
    have hm' : p ^ m = 3 ^ (d + 1) := by
      dsimp only [m, p]
      rw [pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hm', pow_succ]
    dsimp only [G]
    linarith only [hG]
  refine ⟨T, G ^ 2 * (2 * A) + C₀, c₇, hT₀.trans (le_max_left _ _), ?_, hc₇, hc₇₁, ?_⟩
  · linarith only [hC₀, mul_nonneg (sq_nonneg G) (by linarith only [hA] : 0 ≤ 2 * A)]
  intro c₅ hc₅
  let R := 2 * a⁻¹ ^ m * (m.factorial : ℝ) * ((c₅ / 2)⁻¹) ^ m
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨min 1 (c₅ / 4 / R), lt_min one_pos (by positivity), ?_⟩
  intro γ K X hγ hγg hK hX b u hlow hbasic
  have hγ₁ := hγg.trans (min_le_left _ _)
  have hK₁ : 1 ≤ K := hT₀.trans ((le_max_left _ _).trans hK)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hX₀ : 0 ≤ X := zero_le_one.trans (hT₀.trans ((le_max_left _ _).trans hX))
  have hrpow (i : ℕ) : (3 : ℝ) ^ ((i : ℝ) / 128) = p ^ i * p ^ i := by
    dsimp only [p]
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hcut (i : ℕ) (hi : u i ≤ ε) : p ^ i ≤ a⁻¹ / γ := by
    have hpi : 1 ≤ p ^ i := one_le_pow₀ hp.le
    have hs : γ ≤ Real.sqrt γ :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hγ.le, hγ₁])
    rw [le_div_iff₀ hγ, ← one_div, le_div_iff₀ ha]
    refine le_trans ?_ (hi.trans hε₁)
    dsimp only [u]
    rw [hrpow]
    calc
      p ^ i * γ * a = a * (p ^ i * 1) * 1 * γ := by ring
      _ ≤ a * (p ^ i * p ^ i) * K * Real.sqrt γ := by gcongr
  have hmono : Monotone u := by
    intro i j hij
    dsimp only [u]
    rw [hrpow, hrpow]
    have := pow_le_pow_right₀ hp.le hij
    gcongr
  -- the first layer above the fixed level
  have hex : ∃ N, ε < u N := by
    by_contra hcon
    have hall (i : ℕ) : p ^ i ≤ a⁻¹ / γ := hcut i (le_of_not_gt fun h ↦ hcon ⟨i, h⟩)
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (a⁻¹ / γ) hp
    exact absurd (hall i) (not_le.2 hi)
  classical
  let N := Nat.find hex
  have hNspec (i : ℕ) (hi : N ≤ i) : ε < u i := (Nat.find_spec hex).trans_le (hmono hi)
  have hNmin (i : ℕ) (hi : i < N) : u i ≤ ε := le_of_not_gt (Nat.find_min hex hi)
  have hN : N = 0 ∨ p ^ N ≤ 3 * a⁻¹ / γ := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact Or.inl h
    · right
      have h₁ := hcut (N - 1) (hNmin _ (by omega))
      have h₂ : p ≤ 3 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num : (1 / 256 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 3)
      calc
        p ^ N = p * p ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel h]
        _ ≤ 3 * (a⁻¹ / γ) := by gcongr
        _ = _ := by ring
  have hhighsum := hhigh hγ hγ₁ ((le_max_left _ _).trans hK) b N hN hNspec
    fun i hi ↦ hbasic i (hNspec i hi)
  have hGcast (i : ℕ) : (3 : ℝ≥0∞) ^ (d * (i + 2)) = ENNReal.ofReal (G ^ 2) * ENNReal.ofReal (G ^ i) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← pow_add, ← pow_mul,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    congr 2
    ring
  have hlowterm (i : ℕ) (hi : i < N) : (3 : ℝ≥0∞) ^ (d * (i + 2)) * b i ≤
      ENNReal.ofReal (G ^ 2 * A) * (ENNReal.ofReal (G ^ i * Real.exp (-(X * p ^ i))) +
        if p ^ i ≤ a⁻¹ / γ then ENNReal.ofReal (G ^ i * Real.exp (-(c₅ / γ))) else 0) := by
    rw [ite_eq_left (hcut i (hNmin i hi)), hGcast,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (hlow i (hNmin i hi)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hlowsum : (∑ i ∈ Finset.range N, (3 : ℝ≥0∞) ^ (d * (i + 2)) * b i) ≤
      ENNReal.ofReal (G ^ 2 * A * (2 * Real.exp (-X) + Real.exp (-(c₅ / 4 / γ)))) := by
    refine (Finset.sum_le_sum fun i hi ↦ hlowterm i (Finset.mem_range.1 hi)).trans ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (p := G ^ 2 * A) (by positivity)]
    apply mul_le_mul_right
    refine (ENNReal.sum_le_tsum _).trans ?_
    rw [ENNReal.tsum_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    apply add_le_add
    · refine weighted_exponential_series hp hG₀ hX₀ ?_
      rw [le_div_iff₀ (by norm_num), mul_comm G, ← Real.exp_log (show 0 < 2 * G by positivity)]
      exact Real.exp_le_exp.2 ((div_le_iff₀ hlogp).1 ((le_max_right _ _).trans hX))
    · refine (weighted_truncated_exponential_series hp hG₀ (inv_pos.2 ha) hc₅ m hm hγ).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hRγ : R ≤ Real.exp (c₅ / 4 / γ) := by
        have h := (le_div_iff₀ hR).1 (hγg.trans (min_le_right _ _))
        have h' : R ≤ c₅ / 4 / γ := (le_div_iff₀ hγ).2 (by linarith only [h])
        exact h'.trans ((by linarith only : c₅ / 4 / γ ≤ c₅ / 4 / γ + 1).trans (Real.add_one_le_exp _))
      calc
        _ = R * Real.exp (-((c₅ / 2) / γ)) := rfl
        _ ≤ Real.exp (c₅ / 4 / γ) * Real.exp (-((c₅ / 2) / γ)) :=
          mul_le_mul_of_nonneg_right hRγ (Real.exp_pos _).le
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          ring
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := N)]
  refine (add_le_add hlowsum hhighsum).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e₁ : Real.exp (-(c₅ / 4 / γ)) ≤ Real.exp (-(min c₇ (c₅ / 4) / γ)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le))
  have e₂ : Real.exp (-(c₇ / γ)) ≤ Real.exp (-(min c₇ (c₅ / 4) / γ)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le))
  have hGA : 0 ≤ G ^ 2 * A := by positivity
  have hC₀' := zero_le_one.trans hC₀
  have e₃ := (Real.exp_pos (-(min c₇ (c₅ / 4) / γ))).le
  nlinarith only [mul_le_mul_of_nonneg_left e₁ hGA, mul_le_mul_of_nonneg_left e₂ hC₀',
    mul_nonneg hGA e₃, mul_nonneg hC₀' (Real.exp_pos (-X)).le]

/-- The threshold of the cells at one level of the annular sum, against the threshold `K`. -/
theorem annular_level_bounds {K : ℝ} (hK : 0 < K) (i : ℕ) :
    let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
    let k := a * (3 : ℝ) ^ ((i : ℝ) / 128) * K
    let q := ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ i
    1 ≤ q ∧ a * K ≤ k ∧ a ^ 2 * K ^ 2 * q ≤ k ^ 2 := by
  intro a k q
  have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hq : 1 ≤ q := one_le_pow₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hkq : k = a * (q * q) * K := by
    dsimp only [k, q]
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 3
    ring
  have hqq : 1 ≤ q * q := one_le_mul_of_one_le_of_one_le hq hq
  refine ⟨hq, ?_, ?_⟩
  · rw [hkq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hqq) hK.le
  · have h : q ≤ (q * q) ^ 2 := by
      have := pow_le_pow_right₀ hq (by norm_num : 1 ≤ 4)
      nlinarith only [this]
    calc
      _ ≤ a ^ 2 * K ^ 2 * (q * q) ^ 2 := by gcongr
      _ = _ := by rw [hkq]; ring

/-- A cell tail with a general rate gives the annular tail with the same rate. The thresholds
`k_i = a 3^{i/128} K` are the allocations of the threshold `K` to the layers. -/
theorem annulusError_tail_of_cell_tail (d : ℕ) (hd : 1 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {A ε : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ T C c₇ : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 < c₇ ∧ c₇ ≤ 1 ∧ ∀ c₅ : ℝ, 0 < c₅ → ∃ g : ℝ, 0 < g ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ K X : ℝ, T ≤ K → T ≤ X →
          (∀ (z : Vec d) (n : ℤ) (i : ℕ),
            let k := (1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))) * (3 : ℝ) ^ ((i : ℝ) / 128) * K
            k * Real.sqrt γ ≤ ε → M.P.toMeasure {ω | k * Real.sqrt γ < boundedCellError M z n ω} ≤
              ENNReal.ofReal (A * Real.exp (-(X * ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ i)) +
                A * Real.exp (-(c₅ / γ)))) →
          ∀ (z : Vec d) (ι : ℤ),
            M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M ι z ω} ≤
              ENNReal.ofReal (C * Real.exp (-X) + C * Real.exp (-(min c₇ (c₅ / 4) / γ))) := by
  obtain ⟨A₁, c₆, hA₁, hc₆, -, g₁, hg₁, hcell⟩ := boundedCellError_tail d hc
  obtain ⟨T, C, c₇, hT, hC, hc₇, hc₇₁, hsum⟩ :=
    annular_sum_general_rate d hd (A := max A A₁) (hA.trans (le_max_left _ _)) hc₆ hε hε₁
  refine ⟨T, C, c₇, hT, hC, hc₇, hc₇₁, fun c₅ hc₅ ↦ ?_⟩
  obtain ⟨g₂, hg₂, hsum⟩ := hsum c₅ hc₅
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, ?_⟩
  intro γ hγ hγg M hM hrot K X hK hX hlow z ι
  let u (i : ℕ) := (1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))) * (3 : ℝ) ^ ((i : ℝ) / 128) * K * Real.sqrt γ
  let b (i : ℕ) : ℝ≥0∞ := if u i ≤ ε then ENNReal.ofReal
      (max A A₁ * Real.exp (-(X * ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ i)) + max A A₁ * Real.exp (-(c₅ / γ)))
    else ENNReal.ofReal (max A A₁ * Real.exp (-(c₆ * (u i) ^ 2 / γ)) +
      max A A₁ * Real.exp (-(c₆ * (u i) ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ))))
  have hlaw : M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M ι z ω} =
      M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M ι 0 ω} := by
    have h := congrArg (fun μ : Measure (ℤ → ℝ≥0∞) ↦
      μ {W | ENNReal.ofReal (K * Real.sqrt γ) < W ι}) (annulusError_joint_law M hrot z)
    have hS : MeasurableSet {W : ℤ → ℝ≥0∞ | ENNReal.ofReal (K * Real.sqrt γ) < W ι} :=
      measurableSet_lt measurable_const (measurable_pi_apply ι)
    simp only [Measure.map_apply (Measurable.of_eval fun ι ↦ measurable_annulusError M ι z) hS,
      Measure.map_apply (Measurable.of_eval fun ι ↦ measurable_annulusError M ι 0) hS] at h
    exact h
  rw [hlaw]
  have hK₀ : 0 < K := zero_lt_one.trans_le (hT.trans hK)
  have halloc := annulus_allocations (v := K * Real.sqrt γ) (by positivity)
  refine (annulus_union M ι u (K * Real.sqrt γ) (by simpa only [u, mul_assoc] using halloc) b
    fun i y ↦ ?_).trans (hsum hγ (hγg.trans (min_le_right _ _)) hK hX b (fun i hi ↦ ?_)
      fun i hi ↦ ?_)
  · by_cases hi : u i ≤ ε
    · simp only [b, ite_eq_left hi]
      refine (hlow y _ i hi).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr <;> exact le_max_left _ _
    · simp only [b, ite_eq_right hi]
      refine (hcell γ hγ (hγg.trans (min_le_left _ _)) M hM y _ (u i)
        (hε.trans (lt_of_not_ge hi))).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr <;> exact le_max_right _ _
  · change u i ≤ ε at hi
    simp only [b, ite_eq_left hi]
    exact le_rfl
  · change ε < u i at hi
    simp only [b, ite_eq_right (not_le.2 hi)]
    exact le_rfl

end QuenchedIntermittency
