module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Exports.FirstScales
import AnomalousScaling.Proof.Induction.Numerical
import AnomalousScaling.Proof.Induction.Step
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.induction_residue
import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Frozen.tau_properties
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized recurrence

AZ (e.pf.normalized) and the monotonicity of the normalized sequence used with it,
`sections/04-proof.tex:143,172-180`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Exports

/-- **AZ (4.8)**, `e.pf.normalized`, with the monotonicity of `y_a = (1 + β_a)^{-p} 𝒮_p(m_a)` for
`a ≥ J₀ - 1`, under the hypotheses of Lemma 4.2. -/
theorem normalized_ratio_and_monotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (j J₀ : ℕ)
    (hj : 4 ≤ j) (hJ₀ : j + 2 ≤ J₀) :
    ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ p : ℝ, 2 ≤ p → ∀ r : Fin (blockLength κ M.gamma).toNat,
      γ * blockLength κ γ ^ 9 ≤ 1 → C' * p ^ 2 * γ * blockLength κ γ ≤ 1 →
      C' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ →
      (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
        0 < structureFunction M n e e' p (n + 2 + g) ∧
        structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
        |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ) →
    ∀ β μ : ℕ → ℝ, (∀ a, |β a| ≤ C * Real.sqrt γ) →
      (∀ b, J₀ ≤ b → |μ b| ≤ C * γ * blockLength κ γ ^ 4) →
      (∀ b, J₀ ≤ b → |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ C * γ) →
      (∀ b : ℕ, J₀ ≤ b → AlmostMonotone M n e e' p κ r 2 (b - 1) →
        structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b) < ⊤ ∧
        |(structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b)).toReal -
            Real.exp (growthExponent d p * tau M.nu γ cstar
              (residueScale n (blockLength κ M.gamma) r (b - 1)) (blockLength κ γ).toNat) *
              (structureFunction M n e e' p
                (residueScale n (blockLength κ M.gamma) r (b - 1))).toReal -
            p * μ b * (structureFunction M n e e' p
              (residueScale n (blockLength κ M.gamma) r (b - 1 - j))).toReal| ≤
          C * p ^ 2 * γ * (structureFunction M n e e' p
            (residueScale n (blockLength κ M.gamma) r (b - 1))).toReal) →
      let y : ℕ → ℝ := fun a ↦
        (structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a)).toReal /
          (1 + β a) ^ p
      (∀ b : ℕ, J₀ ≤ b →
        0 < y (b - 1) ∧
        |y b / y (b - 1) - Real.exp (growthExponent d p * tau M.nu γ cstar
            (residueScale n (blockLength κ M.gamma) r (b - 1)) (blockLength κ γ).toNat)| ≤
          C' * p ^ 2 * γ) ∧
      MonotoneOn y (Set.Ici (J₀ - 1)) := by
  intro C hC
  obtain ⟨Ci, hind⟩ := induction_residue d hd cstar hcstar κ hκ j J₀ hj hJ₀ C hC
  let K := 100 * ((j : ℝ) + 1) * C ^ 2
  let P := (d : ℝ) + 2
  let D := 4 * P * K
  let C' := max Ci D
  refine ⟨C', ?_⟩
  intro γ hγ hγ' M hM hR n e e' he he' p hp r hnine hrange hbig hfirst β μ hβ hμ hmean hrec y
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hP : 4 ≤ P := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [P]
    linarith only [this]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have h4K : 4 * K ≤ D :=
    mul_le_mul_of_nonneg_right (by linarith only [hP]) hK
  have hKD : K ≤ D := by linarith only [h4K, hK]
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hCC : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hC₀]
  have hjC : 24 * ((j : ℝ) + 1) * C ≤ D := by
    refine le_trans ?_ hKD
    dsimp only [K]
    nlinarith only [mul_le_mul_of_nonneg_left hCC (show 0 ≤ (j : ℝ) + 1 by positivity),
      mul_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity) (sq_nonneg C)]
  have h24 : 24 * C ≤ D := le_trans (by nlinarith only [mul_nonneg hj₀ hC₀]) hjC
  have h12 : 12 * (j : ℝ) * C ≤ D := le_trans (by nlinarith only [mul_nonneg hj₀ hC₀, hC₀]) hjC
  have hjD : (j : ℝ) ≤ D :=
    le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hC hj₀, hC]) hjC
  have hD₁ : 1 ≤ D := le_trans (by linarith only [hC]) h24
  have hD₀ : 0 ≤ D := by linarith only [hD₁]
  let h := (blockLength κ γ).toNat
  have hhr : (r : ℕ) < h := by simpa only [h, hM.1] using r.isLt
  have hh : 0 < h := (Nat.zero_le _).trans_lt hhr
  have hhγ : blockLength κ γ = (h : ℤ) := by dsimp only [h] at hh ⊢; omega
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by rw [hhγ, Int.cast_natCast]
  have hρ (l : ℤ) : 0 ≤ molecularRatio M.nu γ cstar l := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have hmono := hind γ hγ hγ' M hM hR n e e' he he' p hp r hnine
    (le_trans (by gcongr; exacts [by rw [hhR]; positivity, le_max_left _ _]) hrange)
    (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hρ (n + 2)])) hbig)
    hfirst β μ hβ hμ hmean hrec
  replace hrange : D * p ^ 2 * γ * h ≤ 1 := by
    rw [← hhR]
    refine le_trans ?_ hrange
    gcongr
    exacts [by rw [hhR]; positivity, le_max_right _ _]
  replace hbig : D * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ h := by
    rw [← hhR]
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by linarith only [hρ (n + 2)])) hbig
  rw [hhR] at hnine
  -- the small parameters of the range
  let w := p ^ 2 * γ * (h : ℝ)
  let s := Real.sqrt γ
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = γ := Real.sq_sqrt hγ.le
  have hu : 0 ≤ p * s := mul_nonneg hp₀ hs₀
  have hu₂ : (p * s) ^ 2 = p ^ 2 * γ := by rw [mul_pow, hs₂]
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hwD : D * w ≤ 1 := by dsimp only [w]; linarith only [hrange]
  have hw₁ : w ≤ 1 := (le_mul_of_one_le_left hw hD₁).trans hwD
  have hhD : D ≤ h := le_trans (le_mul_of_one_le_right hD₀
    (by linarith only [hρ (n + 2)])) hbig
  have huD : D * (p * s) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    calc
      (D * (p * s)) ^ 2 = D * ((p * s) ^ 2 * D) := by ring
      _ ≤ D * ((p * s) ^ 2 * h) := by gcongr
      _ = D * w := by rw [hu₂]
      _ ≤ 1 ^ 2 := by simpa only [one_pow] using hwD
  have hu₁ : p * s ≤ 1 := (le_mul_of_one_le_left hu hD₁).trans huD
  have hsmall : 6 * C * (p * s) ≤ 1 / 4 := by
    linarith only [(mul_le_mul_of_nonneg_right h24 hu).trans huD]
  have hCs : C * s ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs₀ hp₁) hC₀
    linarith only [this, hsmall]
  have hwindow : (j : ℝ) * (w / 2 + 6 * C * (p * s)) ≤ 1 := by
    linarith only [(mul_le_mul_of_nonneg_right hjD hw).trans hwD,
      (mul_le_mul_of_nonneg_right h12 hu).trans huD]
  have hrpow := Range.range_pow_bounds hp₀ hγ.le hh (c := 1) zero_le_one le_rfl
    (by simpa only [one_pow] using hw₁) hnine
  let t := p * γ * (h : ℝ) ^ 4
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have htu : t ≤ p * s := hrpow.1
  have hwt : w * t ≤ (p * s) ^ 2 := by
    rw [hu₂]
    dsimp only [w, t]
    nlinarith only [hrpow.2]
  have hKu : K * (p * s) ^ 2 ≤ 1 := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul ((mul_le_mul_of_nonneg_right hKD hu).trans huD) hu₁ hu zero_le_one).trans_eq
      (one_mul _)
  -- the clock
  obtain ⟨-, hτbd, -, hρmono⟩ := tau_properties cstar hcstar γ ⟨hγ, hγ'⟩ M.nu M.nu_pos
  let A := growthExponent d p
  have hA : p ^ 2 / (2 * P) ≤ A ∧ A ≤ p ^ 2 / 4 :=
    have H := Range.growth_exponent_bounds hp (show (2 : ℝ) ≤ d by exact_mod_cast hd)
    ⟨H.1, H.2.1⟩
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA.1
  have hlog₁ : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog₂ : Real.log 3 ≤ 2 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hlog₃ : A * (Real.log 3 * γ * h) ≤ w / 2 := calc
    _ ≤ (p ^ 2 / 4) * (2 * γ * h) := mul_le_mul hA.2 (by gcongr)
      (mul_nonneg (mul_nonneg (by linarith only [hlog₁]) hγ.le) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by dsimp only [w]; ring
  let sc : ℕ → ℤ := fun a ↦ residueScale n (blockLength κ M.gamma) r a
  let z : ℕ → ℝ := fun a ↦ A * tau M.nu γ cstar (sc (a - 1)) h
  have hz (a : ℕ) : 0 ≤ z a ∧ z a ≤ w / 2 := by
    refine ⟨mul_nonneg hA₀ (le_trans (div_nonneg ?_ ?_) (hτbd _ _).1),
      (mul_le_mul_of_nonneg_left (hτbd _ _).2 hA₀).trans hlog₃⟩
    · exact mul_nonneg (mul_nonneg (by linarith only [hlog₁]) hγ.le) (Nat.cast_nonneg _)
    · linarith only [hρ (sc (a - 1))]
  -- the structure functions along the residue
  let x : ℕ → ℝ≥0∞ := fun a ↦ structureFunction M n e e' p (sc a)
  have H : ∀ a a' : ℕ, a ≤ a' →
      0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal (3 / 2) * x a' ∧
        structureFunction M n e e' p (n + 2) ≤ ENNReal.ofReal (3 / 2) * x a' :=
    fun a a' haa' ↦ hmono.1 a' a a' haa' le_rfl
  have hxpos (a : ℕ) : 0 < (x a).toReal :=
    ENNReal.toReal_pos (H a a le_rfl).1.ne' (H a a le_rfl).2.1.ne
  let L : ℕ → ℝ := fun a ↦ Real.log (x a).toReal
  let E := w / 2 + 6 * C * (p * s)
  let R : ℕ → ℝ := fun b ↦ (x (b - 1 - j)).toReal / (x (b - 1)).toReal
  have hstep (b : ℕ) (hb : J₀ ≤ b) :
      |L b - L (b - 1)| ≤ E ∧ (|R b - 1| ≤ 2 * (j : ℝ) * E →
        |L b - L (b - 1) - z b - p * μ b| ≤ 50 * ((j : ℝ) + 1) * C ^ 2 * (p * s) ^ 2) := by
    have hH : AlmostMonotone M n e e' p κ r 2 (b - 1) := fun a a' haa' ha' ↦ by
      have h2 : ENNReal.ofReal (3 / 2) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hmono.1 (b - 1) a a' haa' ha'
      exact ⟨h₁, h₂, h₃.trans (mul_le_mul_left h2 _), h₄.trans (mul_le_mul_left h2 _)⟩
    have hrb := (hrec b hb hH).2
    have hb₁ : (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) := by omega
    have hb₂ : ((b - 1 : ℕ) : ℤ) - (j : ℤ) = ((b - 1 - j : ℕ) : ℤ) := by omega
    rw [hb₁, hb₂] at hrb
    change |(x b).toReal - Real.exp (z b) * (x (b - 1)).toReal -
      p * μ b * (x (b - 1 - j)).toReal| ≤ C * p ^ 2 * γ * (x (b - 1)).toReal at hrb
    have hprev := hxpos (b - 1)
    have hq : |(x b).toReal / (x (b - 1)).toReal - Real.exp (z b) - (p * μ b) * R b| ≤
        C * (p * s) ^ 2 := by
      rw [show (x b).toReal / (x (b - 1)).toReal - Real.exp (z b) - p * μ b * R b =
        ((x b).toReal - Real.exp (z b) * (x (b - 1)).toReal -
          p * μ b * (x (b - 1 - j)).toReal) / (x (b - 1)).toReal by dsimp only [R]; field_simp,
        abs_div, abs_of_pos hprev, div_le_iff₀ hprev, hu₂, ← mul_assoc C]
      exact hrb
    have hRle : R b ≤ 3 / 2 := by
      have h' := (H (b - 1 - j) (b - 1) (by omega)).2.2.1
      have h'' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H (b - 1) _ le_rfl).2.1.ne) h'
      rw [ENNReal.toReal_ofReal_mul _ _ (by norm_num)] at h''
      exact (div_le_iff₀ hprev).mpr h''
    have hμ' : |p * μ b| ≤ C * t := by
      have := hμ b hb
      rw [hhR] at this
      rw [abs_mul, abs_of_nonneg hp₀]
      exact (mul_le_mul_of_nonneg_left this hp₀).trans_eq (by dsimp only [t]; ring)
    obtain ⟨-, hqlog, herr⟩ := Proof.residue_step_error hC hu (by linarith only [hsmall])
      hw hw₁ ht htu hwt (Nat.cast_nonneg j) (hz b).1 (hz b).2 hμ'
      (div_nonneg (hxpos _).le hprev.le) hRle hq
    rw [Real.log_div (hxpos b).ne' hprev.ne'] at hqlog herr
    exact ⟨hqlog, herr⟩
  have hall (a : ℕ) (ha : 1 ≤ a) : |L a - L (a - 1)| ≤ E := by
    by_cases haJ : J₀ ≤ a
    · exact (hstep a haJ).1
    obtain ⟨-, -, -, -, hlo, hhi, -⟩ := firstScales_log_comparison hd hcstar ⟨hγ, hγ'⟩ M hM
      n e e' hp r hfirst (show a - 1 ≤ a by omega) (show a < J₀ by omega)
    change -(2 * C * p * s) ≤ Real.log ((x a).toReal / (x (a - 1)).toReal) at hlo
    change Real.log ((x a).toReal / (x (a - 1)).toReal) ≤ ((a : ℝ) - ((a - 1 : ℕ) : ℝ)) *
      Real.log 3 * A * γ * (blockLength κ γ : ℝ) + 2 * C * p * s at hhi
    rw [Real.log_div (hxpos _).ne' (hxpos _).ne'] at hlo hhi
    rw [Nat.cast_sub ha, Nat.cast_one, sub_sub_cancel, one_mul, hhR,
      show Real.log 3 * A * γ * (h : ℝ) = A * (Real.log 3 * γ * h) by ring] at hhi
    have h₀ := mul_nonneg hC₀ hu
    exact abs_le.mpr ⟨by dsimp only [L, E]; linarith only [hlo, hw, h₀],
      by dsimp only [L, E]; linarith only [hhi, hlog₃, h₀]⟩
  have hβpos (a : ℕ) : 0 < 1 + β a := by
    linarith only [(abs_le.mp (hβ a)).1, hCs]
  have hy (a : ℕ) : 0 < y a := div_pos (hxpos a) (Real.rpow_pos_of_pos (hβpos a) _)
  let Y : ℕ → ℝ := fun a ↦ L a - p * Real.log (1 + β a)
  have hlogy (a : ℕ) : Real.log (y a) = Y a := by
    change Real.log ((x a).toReal / (1 + β a) ^ p) = _
    rw [Real.log_div (hxpos a).ne' (Real.rpow_pos_of_pos (hβpos a) _).ne',
      Real.log_rpow (hβpos a)]
  have hY (b : ℕ) (hb : J₀ ≤ b) : |Y b - Y (b - 1) - z b| ≤ K * (p * s) ^ 2 := by
    have hR₀ : 0 < R b := div_pos (hxpos _) (hxpos _)
    have hRlog : |Real.log (R b)| ≤ (j : ℝ) * E := by
      dsimp only [R]
      rw [Real.log_div (hxpos _).ne' (hxpos _).ne', ← abs_neg, neg_sub]
      have := Proof.residue_abs_diff_le L (a := b - 1 - j) (b := b - 1) (by omega)
        (D := E) (fun i hl _ ↦ hall i (by omega))
      rwa [show b - 1 - (b - 1 - j) = j by omega] at this
    have hdist : |R b - 1| ≤ 2 * (j : ℝ) * E := by
      have := Real.abs_exp_sub_one_le (x := Real.log (R b)) (hRlog.trans hwindow)
      rw [Real.exp_log hR₀] at this
      linarith only [this, hRlog]
    have hμ' : |p * μ b| ≤ C * t := by
      have := hμ b hb
      rw [hhR] at this
      rw [abs_mul, abs_of_nonneg hp₀]
      exact (mul_le_mul_of_nonneg_left this hp₀).trans_eq (by dsimp only [t]; ring)
    have hM' := Proof.residue_mean_error hp₁ hC hs₀ hCs ht htu (hβ (b - 1)) (hβ b)
      (hβ (b - 1 - j)) hμ' (by rw [hs₂]; exact hmean b hb)
    rw [show Y b - Y (b - 1) - z b = (L b - L (b - 1) - z b - p * μ b) -
      (p * (Real.log (1 + β b) - Real.log (1 + β (b - 1))) - p * μ b) by dsimp only [Y]; ring]
    refine (abs_sub _ _).trans ((add_le_add ((hstep b hb).2 hdist) hM').trans ?_)
    dsimp only [K]
    nlinarith only [mul_nonneg hj₀ (mul_nonneg (sq_nonneg C) (sq_nonneg (p * s))),
      mul_nonneg (sq_nonneg C) (sq_nonneg (p * s))]
  -- the gain of a block exceeds the error
  have hgain (b : ℕ) (hb : J₀ ≤ b) : K * (p * s) ^ 2 ≤ z b := by
    have hl : n + 2 ≤ sc (b - 1) := by
      have H' := residueScale_step (n := n) r (j := j) (b := b) (by omega)
      dsimp only [sc]
      rw [show ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 by omega]
      exact H'.1.trans H'.2.1
    have hden : 0 < 1 + molecularRatio M.nu γ cstar (n + 2) := by linarith only [hρ (n + 2)]
    have hden' : 0 < 1 + molecularRatio M.nu γ cstar (sc (b - 1)) := by
      linarith only [hρ (sc (b - 1))]
    have hτ : D * γ ≤ tau M.nu γ cstar (sc (b - 1)) h := calc
      _ = γ * D := mul_comm _ _
      _ ≤ γ * (h / (1 + molecularRatio M.nu γ cstar (n + 2))) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hden).mpr hbig) hγ.le
      _ = γ * h / (1 + molecularRatio M.nu γ cstar (n + 2)) := by ring
      _ ≤ Real.log 3 * γ * h / (1 + molecularRatio M.nu γ cstar (sc (b - 1))) := by
        refine div_le_div₀ (mul_nonneg (mul_nonneg (by linarith only [hlog₁]) hγ.le)
          (Nat.cast_nonneg _)) ?_ hden' (by linarith only [hρmono hl])
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hγ.le hlog₁) (Nat.cast_nonneg _)
      _ ≤ _ := (hτbd _ _).1
    calc
      _ ≤ (p ^ 2 / (2 * P)) * (D * γ) := by
        have hP₀ : P ≠ 0 := (show 0 < P by linarith only [hP]).ne'
        rw [hu₂, show (p ^ 2 / (2 * P)) * (D * γ) = 2 * (K * (p ^ 2 * γ)) by
          dsimp only [D]; field_simp; ring]
        linarith only [mul_nonneg hK (mul_nonneg (sq_nonneg p) hγ.le)]
      _ ≤ _ := mul_le_mul hA.1 hτ (mul_nonneg hD₀ hγ.le) hA₀
  refine ⟨fun b hb ↦ ⟨hy _, ?_⟩, ?_⟩
  · rw [show (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega]
    change |y b / y (b - 1) - Real.exp (z b)| ≤ C' * p ^ 2 * γ
    have hδ := hY b hb
    have hratio : y b / y (b - 1) = Real.exp (z b) * Real.exp (Y b - Y (b - 1) - z b) := by
      rw [← Real.exp_add, add_sub_cancel, ← hlogy, ← hlogy,
        ← Real.log_div (hy b).ne' (hy _).ne', Real.exp_log (div_pos (hy _) (hy _))]
    rw [hratio, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (z b) ≤ 2 := by
      have := Real.abs_exp_sub_one_le (x := z b) (by
        rw [abs_of_nonneg (hz b).1]; linarith only [(hz b).2, hw₁])
      rw [abs_of_nonneg (hz b).1] at this
      linarith only [(abs_le.mp this).2, (hz b).2, hw₁]
    calc
      _ ≤ 2 * (2 * (K * (p * s) ^ 2)) :=
        mul_le_mul hexp ((Real.abs_exp_sub_one_le (hδ.trans hKu)).trans
          (mul_le_mul_of_nonneg_left hδ zero_le_two)) (abs_nonneg _) zero_le_two
      _ = (4 * K) * (p ^ 2 * γ) := by rw [hu₂]; ring
      _ ≤ C' * (p ^ 2 * γ) :=
        mul_le_mul_of_nonneg_right (h4K.trans (le_max_right _ _))
          (mul_nonneg (sq_nonneg _) hγ.le)
      _ = _ := by ring
  · intro a ha a' _ haa'
    induction a', haa' using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hJm : J₀ ≤ m + 1 := by
        have : J₀ - 1 ≤ a := ha
        omega
      refine (ih (le_trans ha hm)).trans ((Real.log_le_log_iff (hy _) (hy _)).mp ?_)
      have h' := (abs_le.mp (hY (m + 1) hJm)).1
      rw [Nat.add_sub_cancel] at h'
      rw [hlogy, hlogy]
      linarith only [h', hgain (m + 1) hJm]

end AnomalousScaling.Exports
