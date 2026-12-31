module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AnomalousScaling.Proof.Induction.Step
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical induction along a residue

The recurrence is used conditionally on the previous scales. The induction
tracks the logarithmic increment before and after correcting for the means.
-/

public section

open scoped ENNReal
open Real

namespace AnomalousScaling.Proof

theorem residue_step_error {C u w t q z m R k : ℝ}
    (hC : 1 ≤ C) (hu : 0 ≤ u) (hCu : 3 * C * u ≤ 1 / 2)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (ht : 0 ≤ t) (htu : t ≤ u)
    (hwt : w * t ≤ u ^ 2) (hk : 0 ≤ k)
    (hz : 0 ≤ z) (hzw : z ≤ w / 2)
    (hm : |m| ≤ C * t) (hR : 0 ≤ R) (hR' : R ≤ 3 / 2)
    (hrec : |q - exp z - m * R| ≤ C * u ^ 2) :
    0 < q ∧ |log q| ≤ w / 2 + 6 * C * u ∧
      (|R - 1| ≤ 2 * k * (w / 2 + 6 * C * u) →
        |log q - z - m| ≤ 50 * (k + 1) * C ^ 2 * u ^ 2) := by
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hu₁ : u ≤ 1 := by
    nlinarith only [hCu, mul_le_mul_of_nonneg_right hC hu]
  have hf : |q - exp z| ≤ 3 * C * u := by
    rw [show q - exp z = (q - exp z - m * R) + m * R by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hR]
    have hmul := mul_le_mul hm hR' hR (mul_nonneg hC₀ ht)
    have htu' := mul_le_mul_of_nonneg_left htu hC₀
    have hu₂ := mul_le_mul_of_nonneg_left ((show u ^ 2 ≤ u by nlinarith only [mul_le_mul_of_nonneg_right hu₁ hu])) hC₀
    linarith only [hrec, hmul, htu', hu₂, mul_nonneg hC₀ hu]
  obtain ⟨hq, hlog, herr⟩ := residue_log_step hz hCu hf
  refine ⟨hq, ?_, fun hdist ↦ ?_⟩
  · rw [show log q = (log q - z) + z by ring]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg hz]; linarith only [hlog, hzw])
  have hexp : 1 ≤ exp z := one_le_exp_iff.mpr hz
  have he : |exp z - 1| ≤ w := by
    have h := abs_exp_sub_one_le (x := z) (by
      rw [abs_of_nonneg hz]; linarith only [hw₁, hzw])
    rw [abs_of_nonneg hz] at h
    linarith only [h, hzw]
  have hCt : |m| * w ≤ C * u ^ 2 := calc
    _ ≤ (C * t) * w := mul_le_mul_of_nonneg_right hm hw
    _ = C * (w * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwt hC₀
  have hdelay : |m * (R - 1)| ≤ (k * C + 12 * k * C ^ 2) * u ^ 2 := by
    have htt := mul_le_mul htu le_rfl hu hu
    calc
      _ ≤ C * t * (2 * k * (w / 2 + 6 * C * u)) := by
        rw [abs_mul]
        exact mul_le_mul hm hdist (abs_nonneg _) (mul_nonneg hC₀ ht)
      _ = (k * C) * (w * t) + (12 * k * C ^ 2) * (t * u) := by ring
      _ ≤ (k * C) * u ^ 2 + (12 * k * C ^ 2) * u ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hwt (by positivity))
          (mul_le_mul_of_nonneg_left (by simpa only [pow_two] using htt) (by positivity))
      _ = _ := by ring
  have hlinear :
      |(q - exp z) / exp z - m| ≤ (2 * C + k * C + 12 * k * C ^ 2) * u ^ 2 := by
    have hrewrite : (q - exp z) / exp z - m =
        ((q - exp z - m * R) + m * (R - 1) - m * (exp z - 1)) / exp z := by
      field_simp
      ring
    rw [hrewrite, abs_div, abs_of_pos (exp_pos _)]
    refine (div_le_self (abs_nonneg _) hexp).trans ?_
    refine (abs_sub _ _).trans ?_
    have hmul : |m * (exp z - 1)| ≤ C * u ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans hCt
    linarith only [abs_add_le (q - exp z - m * R) (m * (R - 1)), hrec, hdelay, hmul]
  rw [show log q - z - m = (log q - z - (q - exp z) / exp z) +
    ((q - exp z) / exp z - m) by ring]
  refine (abs_add_le ..).trans ((add_le_add herr hlinear).trans ?_)
  have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hC₀]
  apply le_trans (b := (20 + 13 * k) * C ^ 2 * u ^ 2)
  · nlinarith only [mul_le_mul_of_nonneg_right hC₂ (sq_nonneg u),
      mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hk (sq_nonneg u))]
  · have hb : (20 + 13 * k) ≤ 50 * (k + 1) := by linarith only [hk]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg C) (sq_nonneg u))

theorem residue_mean_error {p C s t βprev βnext βdelay μ : ℝ}
    (hp : 1 ≤ p) (hC : 1 ≤ C) (hs : 0 ≤ s) (hCs : C * s ≤ 1 / 8)
    (ht : 0 ≤ t) (hts : t ≤ p * s)
    (hprev : |βprev| ≤ C * s) (hnext : |βnext| ≤ C * s) (hdelay : |βdelay| ≤ C * s)
    (hμ : |p * μ| ≤ C * t)
    (hmean : |(1 + βdelay) * μ - βnext + βprev| ≤ C * s ^ 2) :
    |p * (log (1 + βnext) - log (1 + βprev)) - p * μ| ≤ 6 * C ^ 2 * (p * s) ^ 2 := by
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hC₀]
  have hsps := le_mul_of_one_le_left hs hp
  have hps : p * s ^ 2 ≤ (p * s) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsps (mul_nonneg hp₀ hs)]
  have heqm : p * (log (1 + βnext) - log (1 + βprev)) - p * μ =
      p * ((log (1 + βnext) - βnext) - (log (1 + βprev) - βprev)) +
        (βdelay * (p * μ) - p * ((1 + βdelay) * μ - βnext + βprev)) := by ring
  rw [heqm]
  have herr := abs_sub (log (1 + βnext) - βnext) (log (1 + βprev) - βprev)
  have he₁ := (residue_log_mean hCs hnext).1
  have he₂ := (residue_log_mean hCs hprev).1
  have hβμ : |βdelay * (p * μ)| ≤ C ^ 2 * (p * s) ^ 2 := calc
    _ ≤ (C * s) * (C * t) := by
      rw [abs_mul]
      exact mul_le_mul hdelay hμ (abs_nonneg _) (mul_nonneg hC₀ hs)
    _ ≤ (C * (p * s)) * (C * (p * s)) := by
      gcongr
    _ = _ := by ring
  have hrem : |p * ((1 + βdelay) * μ - βnext + βprev)| ≤ C ^ 2 * (p * s) ^ 2 := calc
    _ ≤ p * (C * s ^ 2) := by rw [abs_mul, abs_of_nonneg hp₀]; gcongr
    _ = C * (p * s ^ 2) := by ring
    _ ≤ _ := mul_le_mul hC₂ hps (by positivity) (sq_nonneg _)
  have hlin : |p * ((log (1 + βnext) - βnext) - (log (1 + βprev) - βprev))| ≤
      4 * C ^ 2 * (p * s) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hp₀]
    have htmp := mul_le_mul_of_nonneg_left (herr.trans (add_le_add he₁ he₂)) hp₀
    exact htmp.trans (show p * (2 * (C * s) ^ 2 + 2 * (C * s) ^ 2) ≤ 4 * C ^ 2 * (p * s) ^ 2 by
      nlinarith only [mul_le_mul_of_nonneg_left hps (sq_nonneg C)])
  exact (abs_add_le ..).trans (((add_le_add hlin ((abs_sub _ _).trans
    (add_le_add hβμ hrem)))).trans (by ring_nf; exact le_rfl))

private theorem residue_log_comparison {x y : ℝ≥0∞}
    (hx : 0 < x.toReal) (hy : 0 < y.toReal)
    {D : ℝ} (h : log x.toReal - log y.toReal ≤ D) (hD : exp D ≤ 3 / 2) :
    x ≤ ENNReal.ofReal (3 / 2) * y := by
  have hx' := (ENNReal.toReal_pos_iff.mp hx).2.ne
  have hy' := (ENNReal.toReal_pos_iff.mp hy).2.ne
  apply (ENNReal.toReal_le_toReal hx' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy')).mp
  rw [ENNReal.toReal_ofReal_mul _ _ (by norm_num)]
  rw [← log_div hx.ne' hy.ne', log_le_iff_le_exp (div_pos hx hy)] at h
  exact (div_le_iff₀ hy).mp (h.trans hD)

theorem residue_sum_increments (L : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc (a + 1) b, (L i - L (i - 1)) = L b - L a := by
  by_cases h : a = b
  · subst b
    simp
  · have hs := Finset.sum_Icc_sub (m := a + 1) (n := b) (by omega)
      (fun i ↦ L (i - 1))
    simpa only [Nat.add_sub_cancel] using hs

theorem residue_abs_diff_le (L : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {D : ℝ}
    (h : ∀ i, a < i → i ≤ b → |L i - L (i - 1)| ≤ D) :
    |L b - L a| ≤ ((b - a : ℕ) : ℝ) * D := by
  rw [← residue_sum_increments L hab]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.Icc (a + 1) b, D :=
      Finset.sum_le_sum fun i hi ↦ h i (by have := (Finset.mem_Icc.mp hi).1; omega)
        (Finset.mem_Icc.mp hi).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      congr 2
      omega

/-- Apply the numerical recurrence once the starting logarithms and the clock are known. -/
theorem residue_numerical_induction {C C' p s w t : ℝ} {j J : ℕ}
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hs : 0 ≤ s) (hJ : j + 2 ≤ J)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (ht : 0 ≤ t) (htu : t ≤ p * s)
    (hwt : w * t ≤ (p * s) ^ 2)
    (hsmall : 6 * C * (p * s) ≤ 1 / 4)
    (hwindow : (j : ℝ) * (w / 2 + 6 * C * (p * s)) ≤ 1)
    (hconst : 100 * ((j : ℝ) + 1) * C ^ 2 ≤ C')
    (x : ℕ → ℝ≥0∞) (base : ℝ≥0∞) (hbase : 0 < base.toReal)
    (z start β μ : ℕ → ℝ) (hz : ∀ a, 0 ≤ z a ∧ z a ≤ w / 2)
    (hgain : ∀ a, J ≤ a → 100 * ((j : ℝ) + 1) * C ^ 2 * (p * s) ^ 2 ≤ z a)
    (hstart : ∀ a, a < J → 0 < (x a).toReal ∧
      |log (x a).toReal - log base.toReal - start a| ≤ C * (p * s))
    (hstart₀ : ∀ a, 0 ≤ start a) (hstart_mono : Monotone start)
    (hstart_step : ∀ a, 1 ≤ a → a < J → start a - start (a - 1) ≤ w / 2)
    (hβ : ∀ a, |β a| ≤ C * s) (hμ : ∀ b, J ≤ b → |p * μ b| ≤ C * t)
    (hmean : ∀ b, J ≤ b →
      |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ C * s ^ 2)
    (hrec : ∀ b, J ≤ b →
      (∀ a a', a ≤ a' → a' ≤ b - 1 →
        0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧ base ≤ ENNReal.ofReal 2 * x a') →
      x b < ⊤ ∧
      |(x b).toReal - exp (z b) * (x (b - 1)).toReal - p * μ b * (x (b - 1 - j)).toReal| ≤
        C * (p * s) ^ 2 * (x (b - 1)).toReal) :
    (∀ a a', a ≤ a' → 0 < x a ∧ x a < ⊤ ∧
      x a ≤ ENNReal.ofReal (3 / 2) * x a' ∧ base ≤ ENNReal.ofReal (3 / 2) * x a') ∧
      ∀ b, J ≤ b →
        |log ((x b).toReal / (x (J - 1)).toReal) - ∑ a ∈ Finset.Icc J b, z a| ≤
          C' * p * s + C' * ((b : ℝ) - J + 1) * (p * s) ^ 2 := by
  let L : ℕ → ℝ := fun a ↦ log (x a).toReal
  let B : ℕ → ℝ := fun a ↦ p * log (1 + β a)
  let Y : ℕ → ℝ := fun a ↦ L a - B a
  let D := w / 2 + 6 * C * (p * s)
  let K := 100 * ((j : ℝ) + 1) * C ^ 2
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hu : 0 ≤ p * s := mul_nonneg hp₀ hs
  have hCs : C * s ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs hp) hC₀
    linarith only [this, hsmall]
  have hB (a : ℕ) : |B a| ≤ 2 * C * (p * s) := by
    dsimp [B]
    rw [abs_mul, abs_of_nonneg hp₀]
    convert mul_le_mul_of_nonneg_left (residue_log_mean hCs (hβ a)).2 hp₀ using 1
    ring
  have hBdiff (a a' : ℕ) : |B a' - B a| ≤ 4 * C * (p * s) :=
    (abs_sub _ _).trans (by linarith only [hB a, hB a'])
  have hexp : exp (6 * C * (p * s)) ≤ 3 / 2 := by
    have h₀ : 0 ≤ 6 * C * (p * s) := by positivity
    have h := abs_exp_sub_one_le (x := 6 * C * (p * s)) (by
      rw [abs_of_nonneg h₀]; linarith only [hsmall])
    rw [abs_of_nonneg h₀] at h
    linarith only [(abs_le.mp h).2, hsmall]
  have hfirst (a a' : ℕ) (haa' : a ≤ a') (ha' : a' < J) :
      L a - L a' ≤ 2 * C * (p * s) := by
    have h₁ := abs_le.mp (hstart a (haa'.trans_lt ha')).2
    have h₂ := abs_le.mp (hstart a' ha').2
    dsimp [L]
    linarith only [h₁.2, h₂.1, hstart_mono haa']
  let Good := fun a ↦ 0 < (x a).toReal ∧
    (1 ≤ a → |L a - L (a - 1)| ≤ D) ∧
    (J ≤ a → |Y a - Y (a - 1) - z a| ≤ K * (p * s) ^ 2)
  have hy_mono (a a' : ℕ) (ha : J - 1 ≤ a) (haa' : a ≤ a')
      (hgood : ∀ i, a < i → i ≤ a' → Good i) : Y a ≤ Y a' := by
    rw [← sub_nonneg, ← residue_sum_increments Y haa']
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
    have hJ' : J ≤ i := by omega
    have herr := (abs_le.mp ((hgood i (by omega) hr).2.2 hJ')).1
    linarith only [herr, hgain i hJ']
  have hpair (a a' : ℕ) (haa' : a ≤ a') (hgood : ∀ i, i ≤ a' → Good i) :
      x a ≤ ENNReal.ofReal (3 / 2) * x a' ∧ base ≤ ENNReal.ofReal (3 / 2) * x a' := by
    have hdiff : L a - L a' ≤ 6 * C * (p * s) := by
      by_cases ha' : a' < J
      · have := hfirst a a' haa' ha'
        linarith only [this, mul_nonneg hC₀ hu]
      by_cases ha : J - 1 ≤ a
      · have hY := hy_mono a a' ha haa' (fun i _ hi ↦ hgood i hi)
        dsimp [Y] at hY
        linarith only [hY, (abs_le.mp (hBdiff a' a)).2, mul_nonneg hC₀ hu]
      · have hY := hy_mono (J - 1) a' le_rfl (by omega) (fun i _ hi ↦ hgood i hi)
        have hinit := hfirst a (J - 1) (by omega) (by omega)
        dsimp [Y] at hY
        linarith only [hY, hinit, (abs_le.mp (hBdiff a' (J - 1))).2]
    have hbase_diff : log base.toReal - L a' ≤ 6 * C * (p * s) := by
      by_cases ha' : a' < J
      · have := (abs_le.mp (hstart a' ha').2).1
        dsimp [L]
        linarith only [this, hstart₀ a', mul_nonneg hC₀ hu]
      · have hY := hy_mono (J - 1) a' le_rfl (by omega) (fun i _ hi ↦ hgood i hi)
        have hinit := (abs_le.mp (hstart (J - 1) (by omega)).2).1
        dsimp [Y, L] at hY ⊢
        linarith only [hY, hinit, hstart₀ (J - 1), (abs_le.mp (hBdiff a' (J - 1))).2,
          mul_nonneg hC₀ hu]
    exact ⟨residue_log_comparison (hgood a haa').1 (hgood a' le_rfl).1 hdiff hexp,
      residue_log_comparison hbase (hgood a' le_rfl).1 hbase_diff hexp⟩
  have hall (b : ℕ) : Good b := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      by_cases hb : b < J
      · refine ⟨(hstart b hb).1, fun hb₁ ↦ ?_, fun h ↦ False.elim (not_le_of_gt hb h)⟩
        have h₁ := abs_le.mp (hstart b hb).2
        have h₂ := abs_le.mp (hstart (b - 1) (by omega)).2
        have hm := hstart_mono (Nat.sub_le b 1)
        have hs' := hstart_step b hb₁ hb
        apply abs_le.mpr
        dsimp [L, D]
        constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hm, hs', hw, mul_nonneg hC₀ hu]
      · have hbJ : J ≤ b := by omega
        have hprev : 0 < (x (b - 1)).toReal := (ih _ (by omega)).1
        have hdelay : 0 < (x (b - 1 - j)).toReal := (ih _ (by omega)).1
        have hrec' := hrec b hbJ (fun a a' haa' ha' ↦ by
          have ha := ENNReal.toReal_pos_iff.mp (ih a (by omega)).1
          have hpair' := hpair a a' haa' (fun i hi ↦ ih i (by omega))
          have hcoeff : ENNReal.ofReal (3 / 2) ≤ ENNReal.ofReal 2 :=
            ENNReal.ofReal_le_ofReal (by norm_num)
          exact ⟨ha.1, ha.2, hpair'.1.trans (mul_le_mul_of_nonneg_right hcoeff bot_le),
            hpair'.2.trans (mul_le_mul_of_nonneg_right hcoeff bot_le)⟩)
        let q := (x b).toReal / (x (b - 1)).toReal
        let R := (x (b - 1 - j)).toReal / (x (b - 1)).toReal
        have hR : R ≤ 3 / 2 := by
          have hp' := (hpair (b - 1 - j) (b - 1) (by omega) (fun i hi ↦ ih i (by omega))).1
          have ht' := (ENNReal.toReal_le_toReal (ENNReal.toReal_pos_iff.mp hdelay).2.ne
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.toReal_pos_iff.mp hprev).2.ne)).mpr hp'
          rw [ENNReal.toReal_ofReal_mul _ _ (by norm_num)] at ht'
          exact (div_le_iff₀ hprev).mpr ht'
        have hq : |q - exp (z b) - (p * μ b) * R| ≤ C * (p * s) ^ 2 := by
          dsimp [q, R]
          rw [show (x b).toReal / (x (b - 1)).toReal - exp (z b) -
              p * μ b * ((x (b - 1 - j)).toReal / (x (b - 1)).toReal) =
            ((x b).toReal - exp (z b) * (x (b - 1)).toReal -
              p * μ b * (x (b - 1 - j)).toReal) / (x (b - 1)).toReal by
                field_simp,
            abs_div, abs_of_pos hprev, div_le_iff₀ hprev]
          exact hrec'.2
        obtain ⟨hqpos, hqlog, herror⟩ := residue_step_error hC hu (by linarith only [hsmall])
          hw hw₁ ht htu hwt (Nat.cast_nonneg j) (hz b).1 (hz b).2 (hμ b hbJ)
          (div_nonneg hdelay.le hprev.le) hR hq
        have hxpos : 0 < (x b).toReal := (div_pos_iff.mp hqpos).resolve_right (by
          rintro ⟨_, hh⟩; exact (not_lt_of_gt hprev) hh) |>.1
        have hqeq : log q = L b - L (b - 1) := log_div hxpos.ne' hprev.ne'
        refine ⟨hxpos, fun _ ↦ hqeq ▸ hqlog, fun _ ↦ ?_⟩
        have hRlog : |log R| ≤ (j : ℝ) * D := by
          dsimp [R]
          rw [log_div hdelay.ne' hprev.ne', ← abs_neg, neg_sub]
          have h := residue_abs_diff_le L (a := b - 1 - j) (b := b - 1) (by omega)
            (D := D) (fun i hl hr ↦ (ih i (by omega)).2.1 (by omega))
          have he : b - 1 - (b - 1 - j) = j := by omega
          simpa only [he] using h
        have hdist : |R - 1| ≤ 2 * (j : ℝ) * D := by
          have h := abs_exp_sub_one_le (x := log R) (hRlog.trans hwindow)
          rw [exp_log (div_pos hdelay hprev)] at h
          linarith only [h, hRlog]
        have hE := herror hdist
        rw [hqeq] at hE
        have hM := residue_mean_error hp hC hs hCs ht htu (hβ (b - 1)) (hβ b)
          (hβ (b - 1 - j)) (hμ b hbJ) (hmean b hbJ)
        have hrew : Y b - Y (b - 1) - z b =
            (L b - L (b - 1) - z b - p * μ b) -
              (p * (log (1 + β b) - log (1 + β (b - 1))) - p * μ b) := by
          dsimp [Y, B]
          ring
        rw [hrew]
        refine (abs_sub _ _).trans ((add_le_add hE hM).trans ?_)
        dsimp [K]
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
          (mul_nonneg (sq_nonneg C) (sq_nonneg (p * s))),
          mul_nonneg (sq_nonneg C) (sq_nonneg (p * s))]
  refine ⟨fun a a' haa' ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨hpos, hfin⟩ := ENNReal.toReal_pos_iff.mp (hall a).1
    exact ⟨hpos, hfin, hpair a a' haa' (fun i _ ↦ hall i)⟩
  have htel := residue_sum_increments Y (a := J - 1) (b := b) (by omega)
  rw [show J - 1 + 1 = J by omega] at htel
  have hsum : |Y b - Y (J - 1) - ∑ i ∈ Finset.Icc J b, z i| ≤
      ((b : ℝ) - J + 1) * (K * (p * s) ^ 2) := by
    rw [← htel, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.Icc J b, K * (p * s) ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ (hall i).2.2 (Finset.mem_Icc.mp hi).1
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega : J ≤ b + 1)]
        push_cast
        ring
  rw [log_div (hall b).1.ne' (hall (J - 1)).1.ne']
  change |L b - L (J - 1) - ∑ a ∈ Finset.Icc J b, z a| ≤ _
  rw [show L b - L (J - 1) - ∑ a ∈ Finset.Icc J b, z a =
    (B b - B (J - 1)) + (Y b - Y (J - 1) - ∑ a ∈ Finset.Icc J b, z a) by dsimp [Y]; ring]
  refine (abs_add_le ..).trans ((add_le_add (hBdiff (J - 1) b) hsum).trans ?_)
  have hC' : 4 * C ≤ C' := by
    apply le_trans (b := K) _ hconst
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left hC hC₀,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg C), hC]
  have hb' : (J : ℝ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ C' * (p * s) + ((b : ℝ) - J + 1) * (C' * (p * s) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hC' hu)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))
          (by linarith only [hb']))
    _ = _ := by ring

end AnomalousScaling.Proof
