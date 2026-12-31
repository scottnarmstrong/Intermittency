module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Monotone.Basic
import AnomalousScaling.Ext.Range.Choice
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Induction.Numerical
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical induction for the pressure recurrence

*The multifractal structure*, `sections/06-pressure.tex:49-55`. The finite moments are carried in
`ℝ≥0∞`; the recurrence and the normalized ratios are in `ℝ`.
-/

public section

open scoped ENNReal
open Real

namespace AnomalousScaling.Pressure

/-- The AZ residue state, normalization and summed log estimate for the *multifractal structure*
recurrence. -/
theorem residue_pressure_of_recurrence (d j J : ℕ) (hJ : j + 2 ≤ J)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ {γ p R : ℝ} {h : ℕ}, 0 < γ → 1 ≤ p → 0 ≤ R →
      γ * (h : ℝ) ^ 9 ≤ 1 → 2 * D * (p ^ 2 * γ * h) ≤ 1 → D * (1 + R) ≤ h →
    ∀ (x : ℕ → ℝ≥0∞) (base : ℝ≥0∞), 0 < base.toReal →
      |log base.toReal| ≤ C * p * sqrt γ →
    ∀ (Δ β μ : ℕ → ℝ),
      (∀ a, γ * h / (1 + R) ≤ Δ a ∧ Δ a ≤ 2 * γ * h) →
      (∀ a, a < J → 0 < (x a).toReal ∧ |log (x a).toReal| ≤ C * p * sqrt γ) →
      (∀ a, |β a| ≤ C * sqrt γ) →
      (∀ b, J ≤ b → |μ b| ≤ C * γ * (h : ℝ) ^ 4) →
      (∀ b, J ≤ b → |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ C * γ) →
      (∀ b, J ≤ b →
        (∀ a a', a ≤ a' → a' ≤ b - 1 →
          0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧ base ≤ ENNReal.ofReal 2 * x a') →
        x b < ⊤ ∧
        |(x b).toReal - exp (growthExponent d p * Δ b) * (x (b - 1)).toReal -
          p * μ b * (x (b - 1 - j)).toReal| ≤
          C * γ * ((x (b - 1)).toReal + (x (b - 1 - j)).toReal)) →
      let y : ℕ → ℝ := fun a ↦ (x a).toReal / (1 + β a) ^ p
      (∀ a a', a ≤ a' → 0 < x a ∧ x a < ⊤ ∧
        x a ≤ ENNReal.ofReal (3 / 2) * x a' ∧ base ≤ ENNReal.ofReal (3 / 2) * x a') ∧
      (∀ b, J ≤ b → 0 < y (b - 1) ∧
        |y b / y (b - 1) - exp (growthExponent d p * Δ b)| ≤ D * p ^ 2 * γ) ∧
      MonotoneOn y (Set.Ici (J - 1)) ∧
      ∀ b, J ≤ b →
        |log ((x b).toReal / (x (J - 1)).toReal) -
          growthExponent d p * ∑ a ∈ Finset.Icc J b, Δ a| ≤
          D * p * sqrt γ + D * ((b : ℝ) - J + 1) * p ^ 2 * γ := by
  let B := 3 * C
  let K := 100 * ((j : ℝ) + 1) * B ^ 2
  let D := max (24 * ((j : ℝ) + 1) * B) (max (8 * K) (2 * ((d : ℝ) + 2) * K))
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hC]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD₁ : 24 * ((j : ℝ) + 1) * B ≤ D := le_max_left _ _
  have hD₂ : 8 * K ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₃ : 2 * ((d : ℝ) + 2) * K ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have h24 : 24 * B ≤ D := (by nlinarith only [mul_nonneg hj hB0] :
    24 * B ≤ 24 * ((j : ℝ) + 1) * B).trans hD₁
  have h12j : 12 * (j : ℝ) * B ≤ D :=
    (by nlinarith only [mul_nonneg hj hB0, hB0] : _ ≤ 24 * ((j : ℝ) + 1) * B).trans hD₁
  have hjD : (j : ℝ) ≤ D := by nlinarith only [mul_le_mul_of_nonneg_left hB hj, hB0, hD₁]
  have hD : 1 ≤ D := (by linarith only [hB] : 1 ≤ 24 * B).trans h24
  refine ⟨D, hD, ?_⟩
  intro γ p R h hγ hp hR hnine hrange hbig x base hbase hbaseLog Δ β μ hΔ hinit hβ hμ hmean hrec y
  let s := sqrt γ
  let u := p * s
  let w := 2 * (p ^ 2 * γ * h)
  let t := p * γ * (h : ℝ) ^ 4
  let A := growthExponent d p
  let z (a : ℕ) := A * Δ a
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCB : C ≤ B := by dsimp [B]; linarith only [hC0]
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = γ := sq_sqrt hγ.le
  have hu : 0 ≤ u := mul_nonneg hp0 hs
  have hu2 : u ^ 2 = p ^ 2 * γ := by rw [show u = p * s from rfl, mul_pow, hs2]
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hDw : D * w ≤ 1 := by dsimp [w]; linarith only [hrange]
  have hw₁ : w ≤ 1 := (le_mul_of_one_le_left hw hD).trans hDw
  have hhD : D ≤ (h : ℝ) :=
    (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith only [hR])).trans hbig
  have hh : 0 < h := by exact_mod_cast (zero_lt_one.trans_le (hD.trans hhD))
  have hDu : D * u ≤ 1 := le_of_sq_le_sq (calc
    (D * u) ^ 2 = D * (u ^ 2 * D) := by ring
    _ ≤ D * (u ^ 2 * h) := by gcongr
    _ ≤ D * w := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
      rw [hu2]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ 1 ^ 2 := by simpa only [one_pow] using hDw) zero_le_one
  have hu₁ : u ≤ 1 := (le_mul_of_one_le_left hu hD).trans hDu
  have hsmall : 6 * B * u ≤ 1 / 4 := by
    linarith only [(mul_le_mul_of_nonneg_right h24 hu).trans hDu]
  have hwindow : (j : ℝ) * (w / 2 + 6 * B * u) ≤ 1 := by
    linarith only [(mul_le_mul_of_nonneg_right hjD hw).trans hDw,
      (mul_le_mul_of_nonneg_right h12j hu).trans hDu]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hr₁ : p ^ 2 * γ * h ≤ (1 / 2 : ℝ) ^ 2 := by
    have hD₂' : 2 ≤ D := (by linarith only [hB] : 2 ≤ 24 * B).trans h24
    nlinarith only [(mul_le_mul_of_nonneg_right hD₂' hw).trans hDw,
      show w = 2 * (p ^ 2 * γ * h) from rfl]
  have htu : t ≤ u :=
    (Range.range_pow_bounds hp0 hγ.le hh (by norm_num) (by norm_num) hr₁ hnine).1
  have hwt : w * t ≤ u ^ 2 := by
    have hfive := Range.mul_gamma_block_length_pow_five_le_range hγ.le (by norm_num) hr₁
    have hhalf := hfive.trans (mul_le_of_le_one_right (by norm_num) (sqrt_le_one.mpr hnine))
    have ht₀ : 2 * (p * γ * (h : ℝ) ^ 5) ≤ 1 := by linarith only [hhalf]
    rw [hu2, show w * t = (p ^ 2 * γ) * (2 * (p * γ * (h : ℝ) ^ 5)) by dsimp [w, t]; ring]
    exact mul_le_of_le_one_right (by positivity) ht₀
  obtain ⟨hAlo, hAhi, -⟩ := Constants.growthExponent_bounds_of_one_le d hp
  have hA0 : 0 ≤ A := le_trans (by positivity) hAlo
  have hz (a : ℕ) : 0 ≤ z a ∧ z a ≤ w / 2 := by
    have hΔ0 : 0 ≤ Δ a := (by positivity : 0 ≤ γ * h / (1 + R)).trans (hΔ a).1
    refine ⟨mul_nonneg hA0 hΔ0, ?_⟩
    exact (mul_le_mul hAhi (hΔ a).2 hΔ0 (by positivity)).trans_eq (by dsimp [w]; ring)
  have hgain (a : ℕ) : K * u ^ 2 ≤ z a := by
    have hden : 0 < 1 + R := by linarith only [hR]
    have hDΔ : D * γ ≤ Δ a := by
      apply le_trans _ (hΔ a).1
      rw [le_div_iff₀ hden]
      calc
        _ = γ * (D * (1 + R)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbig hγ.le
    calc
      _ = (p ^ 2 / (2 * ((d : ℝ) + 2))) * ((2 * ((d : ℝ) + 2) * K) * γ) := by
        have hd : 0 < (d : ℝ) + 2 := by positivity
        rw [hu2]
        field_simp
      _ ≤ z a := mul_le_mul hAlo ((mul_le_mul_of_nonneg_right hD₃ hγ.le).trans hDΔ)
        (by positivity) hA0
  have hstart (a : ℕ) (ha : a < J) :
      0 < (x a).toReal ∧ |log (x a).toReal - log base.toReal - 0| ≤ B * u := by
    refine ⟨(hinit a ha).1, ?_⟩
    rw [sub_zero]
    exact (abs_sub _ _).trans ((add_le_add (hinit a ha).2 hbaseLog).trans (by
      dsimp [B, u, s]
      nlinarith only [mul_nonneg hC0 hu]))
  have hβ' (a : ℕ) : |β a| ≤ B * s := (hβ a).trans (mul_le_mul_of_nonneg_right hCB hs)
  have hμ' (b : ℕ) (hb : J ≤ b) : |p * μ b| ≤ B * t := by
    rw [abs_mul, abs_of_nonneg hp0]
    calc
      _ ≤ p * (C * γ * (h : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (hμ b hb) hp0
      _ = C * t := by dsimp [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB ht
  have hmean' (b : ℕ) (hb : J ≤ b) :
      |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ B * s ^ 2 := by
    rw [hs2]
    exact (hmean b hb).trans (mul_le_mul_of_nonneg_right hCB hγ.le)
  have hrec' (b : ℕ) (hb : J ≤ b)
      (H : ∀ a a', a ≤ a' → a' ≤ b - 1 →
        0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧ base ≤ ENNReal.ofReal 2 * x a') :
      x b < ⊤ ∧ |(x b).toReal - exp (z b) * (x (b - 1)).toReal -
        p * μ b * (x (b - 1 - j)).toReal| ≤ B * u ^ 2 * (x (b - 1)).toReal := by
    obtain ⟨hf, hbound⟩ := hrec b hb H
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H _ _ le_rfl le_rfl).2.1.ne)
      (H (b - 1 - j) (b - 1) (Nat.sub_le ..) le_rfl).2.2.1
    rw [ENNReal.toReal_ofReal_mul _ _ (by norm_num)] at hle
    have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp
    refine ⟨hf, hbound.trans ?_⟩
    rw [hu2]
    calc
      _ ≤ C * γ * ((x (b - 1)).toReal + 2 * (x (b - 1)).toReal) := by gcongr
      _ = B * γ * (x (b - 1)).toReal := by dsimp [B]; ring
      _ ≤ B * (p ^ 2 * γ) * (x (b - 1)).toReal := by
        gcongr
        exact le_mul_of_one_le_left hγ.le hp2
      _ = _ := by ring
  have hKD : K ≤ D := (by linarith only [hK] : K ≤ 8 * K).trans hD₂
  obtain ⟨hstate, hsum⟩ := Proof.residue_numerical_induction hB hp hs hJ hw hw₁ ht htu hwt
    hsmall hwindow hKD x base hbase z (fun _ ↦ 0) β μ hz (fun a _ ↦ hgain a)
    hstart (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by linarith only [hw])
    hβ' hμ' hmean' hrec'
  have hx (a : ℕ) : 0 < (x a).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨(hstate a a le_rfl).1, (hstate a a le_rfl).2.1⟩
  have hCs : B * s ≤ 1 / 8 := by
    have hsu : s ≤ u := le_mul_of_one_le_left hs hp
    linarith only [mul_le_mul_of_nonneg_left hsu hB0, hsmall]
  have hβpos (a : ℕ) : 0 < 1 + β a := by linarith only [(abs_le.mp (hβ' a)).1, hCs]
  have hy (a : ℕ) : 0 < y a := div_pos (hx a) (rpow_pos_of_pos (hβpos a) _)
  let L (a : ℕ) := log (x a).toReal
  let Y (a : ℕ) := log (y a)
  have hY (a : ℕ) : Y a = L a - p * log (1 + β a) := by
    change log ((x a).toReal / (1 + β a) ^ p) = _
    rw [log_div (hx a).ne' (rpow_pos_of_pos (hβpos a) _).ne', log_rpow (hβpos a), mul_comm]
  have hstep (b : ℕ) (hb : J ≤ b) :
      |L b - L (b - 1)| ≤ w / 2 + 6 * B * u ∧
      (|(x (b - 1 - j)).toReal / (x (b - 1)).toReal - 1| ≤
        2 * (j : ℝ) * (w / 2 + 6 * B * u) →
        |L b - L (b - 1) - z b - p * μ b| ≤ 50 * ((j : ℝ) + 1) * B ^ 2 * u ^ 2) := by
    have h₂ : ENNReal.ofReal (3 / 2) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
    obtain ⟨-, hbound⟩ := hrec' b hb fun a a' haa' _ ↦ by
      obtain ⟨ha, hf, hpair, hbase'⟩ := hstate a a' haa'
      exact ⟨ha, hf, hpair.trans (mul_le_mul_of_nonneg_right h₂ bot_le), hbase'.trans (mul_le_mul_of_nonneg_right h₂ bot_le)⟩
    have hprev := hx (b - 1)
    have hdelay := hx (b - 1 - j)
    let q := (x b).toReal / (x (b - 1)).toReal
    let r := (x (b - 1 - j)).toReal / (x (b - 1)).toReal
    have hq : |q - exp (z b) - (p * μ b) * r| ≤ B * u ^ 2 := by
      have he : q - exp (z b) - (p * μ b) * r =
          ((x b).toReal - exp (z b) * (x (b - 1)).toReal -
            p * μ b * (x (b - 1 - j)).toReal) / (x (b - 1)).toReal := by
        dsimp [q, r]
        field_simp
      rwa [he, abs_div, abs_of_pos hprev, div_le_iff₀ hprev]
    have hr : r ≤ 3 / 2 := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hstate _ _ le_rfl).2.1.ne)
        (hstate (b - 1 - j) (b - 1) (Nat.sub_le ..)).2.2.1
      rw [ENNReal.toReal_ofReal_mul _ _ (by norm_num)] at h
      exact (div_le_iff₀ hprev).mpr h
    obtain ⟨-, hlog, herr⟩ := Proof.residue_step_error hB hu (by linarith only [hsmall])
      hw hw₁ ht htu hwt hj (hz b).1 (hz b).2 (hμ' b hb) (div_nonneg hdelay.le hprev.le) hr hq
    have he : log q = L b - L (b - 1) := log_div (hx b).ne' hprev.ne'
    rw [he] at hlog herr
    exact ⟨hlog, herr⟩
  have hinc (a : ℕ) (ha : 1 ≤ a) : |L a - L (a - 1)| ≤ w / 2 + 6 * B * u := by
    by_cases haJ : J ≤ a
    · exact (hstep a haJ).1
    exact (abs_sub _ _).trans ((add_le_add (hinit a (by omega)).2
      (hinit (a - 1) (by omega)).2).trans (by
        dsimp [B, u, s]
        nlinarith only [hw, mul_nonneg hC0 hu]))
  have hnorm (b : ℕ) (hb : J ≤ b) : |Y b - Y (b - 1) - z b| ≤ K * u ^ 2 := by
    let r := (x (b - 1 - j)).toReal / (x (b - 1)).toReal
    have hr : 0 < r := div_pos (hx _) (hx _)
    have hlog : |log r| ≤ (j : ℝ) * (w / 2 + 6 * B * u) := by
      dsimp [r]
      rw [log_div (hx _).ne' (hx _).ne', ← abs_neg, neg_sub]
      have h := Proof.residue_abs_diff_le L (a := b - 1 - j) (b := b - 1) (by omega)
        (fun i hi _ ↦ hinc i (by omega))
      rwa [show b - 1 - (b - 1 - j) = j by omega] at h
    have hdist := abs_exp_sub_one_le (x := log r) (hlog.trans hwindow)
    rw [exp_log hr] at hdist
    have he := (hstep b hb).2 (hdist.trans (by linarith only [hlog]))
    have hm := Proof.residue_mean_error hp hB hs hCs ht htu (hβ' (b - 1)) (hβ' b)
      (hβ' (b - 1 - j)) (hμ' b hb) (hmean' b hb)
    rw [hY, hY, show
      L b - p * log (1 + β b) - (L (b - 1) - p * log (1 + β (b - 1))) - z b =
        (L b - L (b - 1) - z b - p * μ b) -
          (p * (log (1 + β b) - log (1 + β (b - 1))) - p * μ b) by ring]
    exact (abs_sub _ _).trans ((add_le_add he hm).trans (by
      dsimp [K]
      nlinarith only [mul_nonneg hj (mul_nonneg (sq_nonneg B) (sq_nonneg u)),
        mul_nonneg (sq_nonneg B) (sq_nonneg u)]))
  refine ⟨hstate, fun b hb ↦ ⟨hy _, ?_⟩, ?_, fun b hb ↦ ?_⟩
  · have hKu : K * u ^ 2 ≤ 1 := calc
      _ ≤ D * u ^ 2 := mul_le_mul_of_nonneg_right hKD (sq_nonneg u)
      _ = (D * u) * u := by ring
      _ ≤ 1 := (mul_le_mul hDu hu₁ hu zero_le_one).trans_eq (one_mul _)
    have hzexp : exp (z b) ≤ 2 := by
      have he := abs_exp_sub_one_le (x := z b) (by
        rw [abs_of_nonneg (hz b).1]; linarith only [(hz b).2, hw₁])
      rw [abs_of_nonneg (hz b).1] at he
      linarith only [(abs_le.mp he).2, (hz b).2, hw₁]
    have hratio : y b / y (b - 1) = exp (z b) * exp (Y b - Y (b - 1) - z b) := by
      rw [← exp_add, add_sub_cancel, show Y b = log (y b) from rfl,
        show Y (b - 1) = log (y (b - 1)) from rfl, ← log_div (hy b).ne' (hy _).ne',
        exp_log (div_pos (hy _) (hy _))]
    rw [hratio, ← mul_sub_one, abs_mul, abs_of_pos (exp_pos _)]
    calc
      _ ≤ 2 * (2 * (K * u ^ 2)) := mul_le_mul hzexp
        ((abs_exp_sub_one_le ((hnorm b hb).trans hKu)).trans (by linarith only [hnorm b hb]))
        (abs_nonneg _) (by norm_num)
      _ ≤ D * p ^ 2 * γ := by
        rw [show D * p ^ 2 * γ = D * (p ^ 2 * γ) by ring, ← hu2]
        nlinarith only [mul_le_mul_of_nonneg_right hD₂ (sq_nonneg u),
          mul_nonneg hK (sq_nonneg u)]
  · intro a ha b _ hab
    apply (log_le_log_iff (hy a) (hy b)).mp
    change Y a ≤ Y b
    rw [← sub_nonneg, ← Proof.residue_sum_increments Y hab]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hiJ : J ≤ i := by
      have ha' : J - 1 ≤ a := ha
      have hi' := (Finset.mem_Icc.mp hi).1
      omega
    linarith only [(abs_le.mp (hnorm i hiJ)).1, hgain i]
  · have H := hsum b hb
    dsimp only [z] at H
    rw [← Finset.mul_sum] at H
    rw [show D * ((b : ℝ) - J + 1) * p ^ 2 * γ =
        D * ((b : ℝ) - J + 1) * (p ^ 2 * γ) by ring, ← hu2]
    exact H

end AnomalousScaling.Pressure
