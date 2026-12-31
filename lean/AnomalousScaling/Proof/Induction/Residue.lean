module

public import AnomalousScaling.Model.Block.Scales
public import AnomalousScaling.Model.Core.Range
public import AnomalousScaling.Frozen.residueScale_ge_base
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Induction.Numerical
import AnomalousScaling.Step.Tau.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induction along a residue

Lemma 4.2 of AZ. The clock estimates identify the gain, and the range
arithmetic makes the recurrence error small compared with that gain.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Proof

/-- AZ Lemma 14.13, the residue induction for a function of scale. -/
theorem residue_induction_of_function (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (j J₀ : ℕ) (hj : 4 ≤ j) (hJ₀ : j + 2 ≤ J₀) :
    ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ ν : ℝ, 0 < ν →
    ∀ (n : ℤ) (D : {l : ℤ // n + 2 ≤ l} → ℝ≥0∞),
    ∀ p : ℝ, 2 ≤ p → ∀ res : Fin (blockLength κ γ).toNat,
      γ * blockLength κ γ ^ 9 ≤ 1 → C' * p ^ 2 * γ * blockLength κ γ ≤ 1 →
      C' * (1 + molecularRatio ν γ cstar (n + 2)) ≤ blockLength κ γ →
    -- `x a = 𝒟(m_a)`, `a ≥ 0`, and `𝓗^𝒟_K(b)`
    let x := fun a : ℕ ↦
      D ⟨residueScale n (blockLength κ γ) res a, residueScale_ge_base n _ res a⟩
    let H := fun (K : ℝ) (b : ℕ) ↦ ∀ a a' : ℕ, a ≤ a' → a' ≤ b →
      0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal K * x a' ∧
        D ⟨n + 2, le_rfl⟩ ≤ ENNReal.ofReal K * x a'
    -- (i) the conclusion of Proposition 3.9 for `𝒟`
    (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < D ⟨n + 2 + g, by omega⟩ ∧ D ⟨n + 2 + g, by omega⟩ < ⊤ ∧
      |Real.log ((D ⟨n + 2 + g, by omega⟩).toReal / (D ⟨n + 2, le_rfl⟩).toReal) -
        growthExponent d p * tau ν γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ) →
    -- (ii)
    ∀ β μ : ℕ → ℝ, (∀ a, |β a| ≤ C * Real.sqrt γ) →
      (∀ b, J₀ ≤ b → |μ b| ≤ C * γ * blockLength κ γ ^ 4) →
      (∀ b, J₀ ≤ b → |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ C * γ) →
    -- (iii) the recurrence for `𝒟` at the steps `b ≥ J₀` at which `𝓗^𝒟_2(b − 1)` holds
      (∀ (b : ℕ) (hb : J₀ ≤ b), H 2 (b - 1) →
        let hs := residueScale_step (n := n) res (j := j) (b := b) (by omega)
        x b < ⊤ ∧
        |(x b).toReal -
            Real.exp (growthExponent d p * tau ν γ cstar
              (residueScale n (blockLength κ γ) res (b - 1)) (blockLength κ γ).toNat) *
              (D ⟨residueScale n (blockLength κ γ) res (b - 1), hs.1.trans hs.2.1⟩).toReal -
            p * μ b * (D ⟨residueScale n (blockLength κ γ) res (b - 1 - j), hs.1⟩).toReal| ≤
          C * p ^ 2 * γ *
            (D ⟨residueScale n (blockLength κ γ) res (b - 1), hs.1.trans hs.2.1⟩).toReal) →
      (∀ b : ℕ, H (3 / 2) b) ∧
      ∀ b : ℕ, J₀ ≤ b →
        |Real.log ((x b).toReal /
            (D ⟨residueScale n (blockLength κ γ) res (J₀ - 1),
              by have h0 := residueScale_ge_base n (blockLength κ γ) res (J₀ - 1)
                 rwa [Nat.cast_sub (by omega : 1 ≤ J₀), Nat.cast_one] at h0⟩).toReal) -
          growthExponent d p * ∑ a ∈ Finset.Icc J₀ b, tau ν γ cstar
            (residueScale n (blockLength κ γ) res (a - 1)) (blockLength κ γ).toNat| ≤
          C' * p * Real.sqrt γ + C' * (b - J₀ + 1) * p ^ 2 * γ := by
  intro C hC
  let K := 100 * ((j : ℝ) + 1) * C ^ 2
  let P := (d : ℝ) + 2
  let C' := 4 * P * K
  refine ⟨C', ?_⟩
  intro γ hγ _ ν _ n D p hp r hnine hrange hbig
  dsimp only
  intro hstart β μ hβ hμ hmean hrec
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₀ : 0 ≤ p := hp₁.trans' zero_le_one
  have hC₀ : 0 ≤ C := hC.trans' zero_le_one
  have hP : 1 ≤ P := by dsimp [P]; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCK : K ≤ C' := by
    exact le_mul_of_one_le_left hK (by linarith only [hP])
  have hjC : 24 * ((j : ℝ) + 1) * C ≤ C' := by
    have hc₂ : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hC₀]
    apply le_trans _ hCK
    dsimp [K]
    have hJ : 0 ≤ (j : ℝ) + 1 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hc₂ hJ, mul_nonneg hJ (sq_nonneg C)]
  have hj₁ : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hC' : 1 ≤ C' := by
    have h := mul_le_mul hj₁ hC zero_le_one (by positivity)
    nlinarith only [h, hjC]
  let h := (blockLength κ γ).toNat
  have hrlt : (r : ℕ) < h := r.isLt
  have hh : 0 < h := (Nat.zero_le _).trans_lt hrlt
  have hhγ : blockLength κ γ = (h : ℤ) := by
    dsimp [h]
    have hpos : 0 ≤ blockLength κ γ :=
      Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
    exact (Int.toNat_of_nonneg hpos).symm
  rw [hhγ, Int.cast_natCast] at hnine hrange hbig
  let ρ := molecularRatio ν γ cstar
  let τ := tau ν γ cstar
  have hρ (l : ℤ) : ρ l = ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := rfl
  have hτ (l : ℤ) (g : ℕ) :
      τ l g = 1 / 2 * Real.log ((ρ l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) / (1 + ρ l)) := rfl
  have hρ₀ (l : ℤ) : 0 ≤ ρ l := by
    rw [hρ]; have := hcstar.1; positivity
  have hρmono := Tau.varrho_antitone hcstar.1 hγ hρ
  have hτbounds := Tau.tau_bounds hcstar.1 hγ hρ hτ
  have hτadd := Tau.tau_add hcstar.1 hγ hρ hτ
  have hlog₀ : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog₂ : Real.log 3 ≤ 2 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hτ₀ (l : ℤ) (g : ℕ) : 0 ≤ τ l g :=
    (show 0 ≤ Real.log 3 * γ * g / (1 + ρ l) by
      have := hρ₀ l
      have := zero_le_one.trans hlog₀
      positivity).trans (hτbounds l g).1
  have hhC : C' ≤ (h : ℝ) := by
    apply le_trans _ hbig
    exact le_mul_of_one_le_right (zero_le_one.trans hC') (by linarith only [hρ₀ (n + 2)])
  let A := growthExponent d p
  let w := p ^ 2 * γ * (h : ℝ)
  let s := Real.sqrt γ
  let t := p * γ * (h : ℝ) ^ 4
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = γ := Real.sq_sqrt hγ.le
  have hu : 0 ≤ p * s := mul_nonneg hp₀ hs
  have hu₂ : (p * s) ^ 2 = p ^ 2 * γ := by rw [mul_pow, hs₂]
  have hwC : C' * w ≤ 1 := by dsimp [w]; linarith only [hrange]
  have hw₁ : w ≤ 1 := (le_mul_of_one_le_left hw hC').trans hwC
  have huC : C' * (p * s) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    calc
      (C' * (p * s)) ^ 2 = C' * ((p * s) ^ 2 * C') := by ring
      _ ≤ C' * ((p * s) ^ 2 * h) := by gcongr
      _ = C' * w := by rw [hu₂]
      _ ≤ 1 ^ 2 := by simpa only [one_pow] using hwC
  have hsmall : 6 * C * (p * s) ≤ 1 / 4 := by
    have h24C : 24 * C ≤ C' := by
      apply le_trans _ hjC
      nlinarith only [mul_le_mul_of_nonneg_right hj₁ hC₀]
    have := (mul_le_mul_of_nonneg_right h24C hu).trans huC
    linarith only [this]
  have hwindow : (j : ℝ) * (w / 2 + 6 * C * (p * s)) ≤ 1 := by
    have hjHalf : (j : ℝ) ≤ C' := by
      apply le_trans _ hjC
      nlinarith only [mul_le_mul_of_nonneg_left hC (show 0 ≤ (j : ℝ) + 1 by positivity),
        Nat.cast_nonneg (α := ℝ) j]
    have hjTwelve : 12 * (j : ℝ) * C ≤ C' := by
      apply le_trans _ hjC
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hC₀, hC₀]
    have h₁ := (mul_le_mul_of_nonneg_right hjHalf hw).trans hwC
    have h₂ := (mul_le_mul_of_nonneg_right hjTwelve hu).trans huC
    linarith only [h₁, h₂]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrpow := Range.range_pow_bounds hp₀ hγ.le hh (c := 1) zero_le_one le_rfl
    (by simpa only [one_pow] using hw₁) hnine
  have htu : t ≤ p * s := by dsimp [t, s]; linarith only [hrpow.1]
  have hwt : w * t ≤ (p * s) ^ 2 := by
    rw [hu₂]
    dsimp [w, t]
    nlinarith only [hrpow.2]
  have hA : p ^ 2 / (2 * P) ≤ A ∧ A ≤ p ^ 2 / 4 :=
    let H := Range.growth_exponent_bounds hp (show (2 : ℝ) ≤ d by exact_mod_cast hd)
    ⟨H.1, H.2.1⟩
  have hA₀ : 0 ≤ A := (show 0 ≤ p ^ 2 / (2 * P) by
    have : 0 ≤ P := zero_le_one.trans hP
    positivity).trans hA.1
  have hclock (l : ℤ) : 0 ≤ A * τ l h ∧ A * τ l h ≤ w / 2 := by
    refine ⟨mul_nonneg hA₀ (hτ₀ l h), ?_⟩
    calc
      _ ≤ A * (Real.log 3 * γ * h) := mul_le_mul_of_nonneg_left (hτbounds l h).2 hA₀
      _ ≤ (p ^ 2 / 4) * (2 * γ * h) :=
        mul_le_mul hA.2 (by gcongr) (by positivity) (by positivity)
      _ = _ := by dsimp [w]; ring
  let base := D ⟨n + 2, le_rfl⟩
  let x : ℕ → ℝ≥0∞ := fun a ↦
    D ⟨residueScale n (blockLength κ γ) r a, residueScale_ge_base n _ r a⟩
  let z : ℕ → ℝ := fun a ↦ A * τ (residueScale n (blockLength κ γ) r ((a : ℤ) - 1)) h
  let g : ℕ → ℕ := fun a ↦ (r : ℕ) + a * h
  let start : ℕ → ℝ := fun a ↦ A * τ (n + 2) (g a)
  have hscale (a : ℕ) : residueScale n (blockLength κ γ) r (a : ℤ) = n + 2 + (g a : ℤ) := by
    simp only [residueScale, g, Nat.cast_add, Nat.cast_mul]
    calc
      _ = n + 2 + (r : ℕ) + (a : ℤ) * (h : ℤ) :=
        congrArg (fun k : ℤ ↦ n + 2 + (r : ℕ) + (a : ℤ) * k) hhγ
      _ = _ := by ring
  have hbase : 0 < base.toReal := by
    obtain ⟨hp', hf', _⟩ := hstart 0 (by rw [hhγ]; positivity)
    have he : D ⟨n + 2 + (0 : ℕ), by omega⟩ = base := by
      exact congrArg D (Subtype.ext (by simp only [Nat.cast_zero, add_zero]))
    rw [← he]
    exact ENNReal.toReal_pos_iff.mpr ⟨hp', hf'⟩
  have hstart' (a : ℕ) (ha : a < J₀) : 0 < (x a).toReal ∧
      |Real.log (x a).toReal - Real.log base.toReal - start a| ≤ C * (p * s) := by
    have hgle : g a ≤ J₀ * h := by
      calc
        g a ≤ (a + 1) * h := by dsimp [g]; rw [Nat.add_mul, one_mul]; omega
        _ ≤ J₀ * h := Nat.mul_le_mul_right h (by omega)
    have hgle' : (g a : ℤ) ≤ J₀ * blockLength κ γ := by rw [hhγ]; exact_mod_cast hgle
    obtain ⟨hpos, hfin, herr⟩ := hstart (g a) hgle'
    have he : x a = D ⟨n + 2 + g a, by omega⟩ :=
      congrArg D (Subtype.ext (hscale a))
    have hxp : 0 < (x a).toReal :=
      he ▸ ENNReal.toReal_pos_iff.mpr ⟨hpos, hfin⟩
    refine ⟨hxp, ?_⟩
    rw [← Real.log_div hxp.ne' hbase.ne']
    rw [he]
    dsimp [base, start, A, τ, s]
    exact herr.trans_eq (by ring)
  have hstart_mono : Monotone start := by
    intro a b hab
    have hg : g a ≤ g b := Nat.add_le_add_left (Nat.mul_le_mul_right h hab) _
    have hsplit : g b = g a + (g b - g a) := by omega
    have hadd := hτadd (n + 2) (g a) (g b - g a)
    rw [← hsplit] at hadd
    dsimp [start]
    rw [hadd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hτ₀ _ _)) hA₀
  have hstart_step (a : ℕ) (ha : 1 ≤ a) : start a - start (a - 1) ≤ w / 2 := by
    have hsplit : g a = g (a - 1) + h := by
      dsimp [g]
      have he : a - 1 + 1 = a := by omega
      nth_rw 1 [← he]
      rw [Nat.add_mul, one_mul, Nat.add_assoc]
    have hadd := hτadd (n + 2) (g (a - 1)) h
    rw [← hsplit] at hadd
    dsimp [start]
    rw [hadd, mul_add, add_sub_cancel_left]
    exact (hclock _).2
  have hzgain (a : ℕ) (ha : J₀ ≤ a) : K * (p * s) ^ 2 ≤ z a := by
    let l := residueScale n (blockLength κ γ) r ((a : ℤ) - 1)
    have hl : n + 2 ≤ l :=
      (residueScale_step r (j := j) (b := a) (by omega)).1.trans
        (residueScale_step r (j := j) (b := a) (by omega)).2.1
    have hden : 0 < 1 + ρ (n + 2) := by linarith only [hρ₀ (n + 2)]
    have hlt : 0 < 1 + ρ l := by linarith only [hρ₀ l]
    have htau : C' * γ ≤ τ l h := by
      calc
        _ ≤ γ * ((h : ℝ) / (1 + ρ (n + 2))) := by
          rw [mul_comm C' γ]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hden).mpr hbig) hγ.le
        _ = γ * h / (1 + ρ (n + 2)) := by ring
        _ ≤ (Real.log 3 * γ * h) / (1 + ρ l) := by
          apply (div_le_div_of_nonneg_left (by positivity) hlt (by linarith only [hρmono hl])).trans
          gcongr
          exact le_mul_of_one_le_left hγ.le hlog₀
        _ ≤ _ := (hτbounds l h).1
    change _ ≤ A * τ l h
    calc
      _ ≤ (p ^ 2 / (2 * P)) * (C' * γ) := by
        rw [hu₂]
        have hPpos : 0 < P := zero_lt_one.trans_le hP
        have he : (p ^ 2 / (2 * P)) * (C' * γ) = 2 * (K * (p ^ 2 * γ)) := by
          dsimp [C']
          field_simp
          ring
        rw [he]
        linarith only [mul_nonneg hK (mul_nonneg (sq_nonneg p) hγ.le)]
      _ ≤ _ := mul_le_mul hA.1 htau (by positivity) hA₀
  have hμ' (b : ℕ) (hb : J₀ ≤ b) : |p * μ b| ≤ C * t := by
    have hhμ := hμ b hb
    rw [hhγ, Int.cast_natCast] at hhμ
    rw [abs_mul, abs_of_nonneg hp₀]
    calc
      _ ≤ p * (C * γ * (h : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hhμ hp₀
      _ = _ := by dsimp [t]; ring
  have hrec' (b : ℕ) (hb : J₀ ≤ b)
      (H : ∀ a a' : ℕ, a ≤ a' → a' ≤ b - 1 →
        0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧ base ≤ ENNReal.ofReal 2 * x a') :
      x b < ⊤ ∧
      |(x b).toReal - Real.exp (z b) * (x (b - 1)).toReal - p * μ b * (x (b - 1 - j)).toReal| ≤
        C * (p * s) ^ 2 * (x (b - 1)).toReal := by
    have hb₁ : (↑(b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hb₂ : (↑(b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j := by omega
    rw [hu₂]
    obtain ⟨hfin, hbound⟩ := hrec b hb H
    have hs := residueScale_step (n := n) r (j := j) (b := b) (by omega)
    have hprev : x (b - 1) =
        D ⟨residueScale n (blockLength κ γ) r ((b : ℤ) - 1), hs.1.trans hs.2.1⟩ :=
      congrArg D (Subtype.ext (congrArg (residueScale n (blockLength κ γ) r) hb₁))
    have hlag : x (b - 1 - j) =
        D ⟨residueScale n (blockLength κ γ) r ((b : ℤ) - 1 - j), hs.1⟩ :=
      congrArg D (Subtype.ext (congrArg (residueScale n (blockLength κ γ) r) hb₂))
    refine ⟨hfin, ?_⟩
    rw [hprev, hlag]
    exact hbound.trans_eq (by ring)
  obtain ⟨hmono, hsum⟩ := residue_numerical_induction hC hp₁ hs hJ₀ hw hw₁ ht htu hwt
    hsmall hwindow hCK x base hbase z start β μ (fun _ ↦ hclock _) hzgain hstart'
    (fun _ ↦ mul_nonneg hA₀ (hτ₀ _ _)) hstart_mono (fun a ha _ ↦ hstart_step a ha)
    hβ hμ' (fun b hb ↦ by rw [hs₂]; exact hmean b hb) hrec'
  refine ⟨fun b a a' haa' _ ↦ hmono a a' haa', fun b hb ↦ ?_⟩
  have hsumb := hsum b hb
  dsimp only [z, A, τ] at hsumb
  rw [← Finset.mul_sum, hu₂] at hsumb
  have hJ₁ : (↑(J₀ - 1 : ℕ) : ℤ) = (J₀ : ℤ) - 1 := by omega
  have hprev : x (J₀ - 1) =
      D ⟨residueScale n (blockLength κ γ) r ((J₀ : ℤ) - 1),
        hJ₁ ▸ residueScale_ge_base n _ r (J₀ - 1)⟩ :=
    congrArg D (Subtype.ext (congrArg (residueScale n (blockLength κ γ) r) hJ₁))
  rw [hprev] at hsumb
  exact hsumb.trans_eq (by dsimp [s]; ring)

/-- AZ Lemma 4.2 (induction along a residue). -/
theorem induction_residue (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
      (∀ b : ℕ, AlmostMonotone M n e e' p κ r (3 / 2) b) ∧
      ∀ b : ℕ, J₀ ≤ b →
        |Real.log ((structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b)).toReal /
            (structureFunction M n e e' p
              (residueScale n (blockLength κ M.gamma) r (J₀ - 1))).toReal) -
          growthExponent d p * ∑ a ∈ Finset.Icc J₀ b, tau M.nu γ cstar
            (residueScale n (blockLength κ M.gamma) r (a - 1)) (blockLength κ γ).toNat| ≤
          C' * p * Real.sqrt γ + C' * (b - J₀ + 1) * p ^ 2 * γ := by
  intro C hC
  obtain ⟨C', h⟩ := residue_induction_of_function d hd cstar hcstar κ hκ j J₀ hj hJ₀ C hC
  refine ⟨C', ?_⟩
  intro γ hγ hγmax M hM _ n e e' _ _ p hp
  have hγM := hM.1
  subst γ
  exact h M.gamma hγ hγmax M.nu M.nu_pos n (fun l ↦ structureFunction M n e e' p l) p hp

end AnomalousScaling.Proof
