module

public import Algsuperdiff.Section5.Support.ConfinementScaleMinimality
public import Algsuperdiff.Section5.Support.IntrinsicScale
public import Algsuperdiff.Section5.Support.AuxiliaryScale
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Algsuperdiff.Section5.Provider.PthMomentProcessScale
import Algsuperdiff.Section5.Support.ConfinementScaleRandomMoments

/-! # The small-viscosity branch and the confinement gate -/

public section

namespace SpontaneousStochasticity.Threshold

open Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open MeasureTheory Set Filter
open scoped ENNReal

/-- At fixed positive time, all viscosities up to the explicit cutoff
give the inviscid branch of the displacement minimum. -/
theorem displacementMinScale_eq_inviscid_below_cutoff {cstar gamma t : ℝ} (m : ℤ)
    (hcstar : 0 < cstar) (hg : 0 < gamma) (ht : 0 < t) :
    let b := (cstar⁻¹ * gamma) ^ (1 / 2 : ℝ) *
      (((3 : ℝ) ^ m) ^ (2 - gamma) / t) ^ (1 - gamma)⁻¹
    0 < (3 : ℝ) ^ (2 * m) / (t * b) ∧
    ∀ nu : ℝ, 0 < nu → nu ≤ (3 : ℝ) ^ (2 * m) / (t * b) →
      displacementMinScale nu cstar gamma t m = b := by
  intro b
  have hb : 0 < b := by dsimp only [b]; positivity
  have htb := mul_pos ht hb
  refine ⟨div_pos (by positivity) htb, ?_⟩
  intro nu hnu hcut
  apply min_eq_right
  apply (le_div_iff₀ (mul_pos hnu ht)).2
  calc
    b * (nu * t) = nu * (t * b) := by ring
    _ ≤ _ := (le_div_iff₀ htb).1 hcut

private theorem confinement_gate {nu cstar gamma t K c : ℝ} {S : ℤ → ℝ} {m : ℤ}
    (hnu : 0 < nu) (hcstar : 0 < cstar) (hg : 0 < gamma) (hg1 : gamma < 1)
    (hgc : gamma ≤ cstar) (ht : 0 < t) (hK : 1 ≤ K) (hc : 0 < c)
    (hcK : (100 : ℝ) ≤ c * K ^ (2 : ℕ)) (hS : ∀ k, 0 ≤ S k)
    (hm : IsConfinementScale (widenedScale S)
      (K * Real.sqrt (1 + |Real.log gamma|) * intrinsicScale nu cstar gamma t) m) :
    100 * |Real.log gamma| ≤ c * displacementMinScale nu cstar gamma t m ∧
      ∀ k : ℤ, m ≤ k → S k ≤ displacementMinScale nu cstar gamma t k := by
  let R := intrinsicScale nu cstar gamma t
  let A := K * Real.sqrt (1 + |Real.log gamma|)
  let L := A * R
  have hR : 0 < R := intrinsicScale_pos hnu hcstar hg ht
  have hK0 := zero_lt_one.trans_le hK
  have hA1 : 1 ≤ A := by
    have hs : 1 ≤ Real.sqrt (1 + |Real.log gamma|) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))
    calc
      1 ≤ K := hK
      _ ≤ A := le_mul_of_one_le_right hK0.le hs
  have hA := zero_lt_one.trans_le hA1
  have hL : 0 < L := mul_pos hA hR
  have hLm : L ≤ (3 : ℝ) ^ m := le_three_zpow_of_isConfinementScale' le_rfl hm
  have hRm : R ≤ (3 : ℝ) ^ m := (le_mul_of_one_le_left hR.le hA1).trans hLm
  have hscale (k : ℤ) (hk : m ≤ k) :
      ((3 : ℝ) ^ k / R) ^ (2 : ℕ) ≤ displacementMinScale nu cstar gamma t k := by
    have hRk := hRm.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk)
    have h := sq_div_intrinsicScale_le_displacementMinScale hnu hcstar hg hg1 hgc ht hRk
    rw [displacementMinScale, ← show ((3 : ℝ) ^ k) ^ (2 : ℕ) = (3 : ℝ) ^ (2 * k) by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      omega]
    exact h
  constructor
  · have hratio : A ≤ (3 : ℝ) ^ m / R := (le_div_iff₀ hR).2 hLm
    have hsq := pow_le_pow_left₀ hA.le hratio 2
    have hA2 : A ^ (2 : ℕ) = K ^ (2 : ℕ) * (1 + |Real.log gamma|) := by
      dsimp only [A]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (c * K ^ (2 : ℕ)) * |Real.log gamma| :=
        mul_le_mul_of_nonneg_right hcK (abs_nonneg _)
      _ ≤ c * A ^ (2 : ℕ) := by
        rw [hA2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsq.trans (hscale m le_rfl)) hc.le
  · intro k hk
    have hw : 0 < (3 : ℝ) ^ (-2 * (k - m)) := zpow_pos (by norm_num) _
    have hX : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
    have hterm : ENNReal.ofReal (S k * (3 : ℝ) ^ (-2 * (k - m))) ≤ widenedScale S m :=
      le_iSup_of_le ⟨k, hk⟩ le_rfl
    have hprodE : ENNReal.ofReal L *
        ENNReal.ofReal (S k * (3 : ℝ) ^ (-2 * (k - m))) ≤ ENNReal.ofReal ((3 : ℝ) ^ m) :=
      (mul_le_mul_right (hterm.trans le_add_self) _).trans hm.1
    rw [← ENNReal.ofReal_mul hL.le] at hprodE
    have hprod := (ENNReal.ofReal_le_ofReal_iff hX.le).1 hprodE
    have hRleL : R ≤ L := le_mul_of_one_le_left hR.le hA1
    have hwX : (3 : ℝ) ^ (-2 * (k - m)) * ((3 : ℝ) ^ k) ^ (2 : ℕ) =
        ((3 : ℝ) ^ m) ^ (2 : ℕ) := by
      simp only [← zpow_natCast ((3 : ℝ) ^ k) 2, ← zpow_natCast ((3 : ℝ) ^ m) 2, ← zpow_mul]
      rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      omega
    have hsq : S k * R ^ (2 : ℕ) ≤ ((3 : ℝ) ^ k) ^ (2 : ℕ) := by
      apply le_of_mul_le_mul_left _ hw
      rw [hwX]
      calc
        _ = (R * (S k * (3 : ℝ) ^ (-2 * (k - m)))) * R := by ring
        _ ≤ (L * (S k * (3 : ℝ) ^ (-2 * (k - m)))) * R :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hRleL (mul_nonneg (hS k) hw.le)) hR.le
        _ ≤ (3 : ℝ) ^ m * (3 : ℝ) ^ m := mul_le_mul hprod hRm hR.le hX.le
        _ = _ := (pow_two _).symm
    rw [← le_div_iff₀ (pow_pos hR 2), ← div_pow] at hsq
    exact hsq.trans (hscale k hk)

/-- The ABK confinement selector applied to the SS threshold schedule.
Uniform moments at order (2q) give the radius moment at order (q). -/
theorem exit_threshold_confinement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : ℤ → Ω → ℝ} (hmS : ∀ k, Measurable (S k))
    (hS : ∀ k j, 0 ≤ S k j) {nu cstar gamma t K c C q : ℝ}
    (hnu : 0 < nu) (hcstar : 0 < cstar) (hg : 0 < gamma) (hg1 : gamma < 1)
    (hgc : gamma ≤ cstar) (ht : 0 < t) (hK : 1 ≤ K) (hc : 0 < c)
    (hcK : (100 : ℝ) ≤ c * K ^ (2 : ℕ)) (hC : 1 ≤ C) (hq : 1 ≤ q)
    (hmom : ∀ k : ℤ, (∫⁻ j, ENNReal.ofReal (S k j) ^ (2 * q) ∂μ) ≤
      ENNReal.ofReal C ^ (2 * q)) :
    let L := K * Real.sqrt (1 + |Real.log gamma|) * intrinsicScale nu cstar gamma t
    let m := confinementScale S L
    Measurable m ∧
    (∀ᵐ j ∂μ,
      IsConfinementScale (fun n => widenedScale (fun k => S k j) n) L (m j) ∧
      ⌈Real.log L / Real.log 3⌉ ≤ m j ∧
      100 * |Real.log gamma| ≤ c * displacementMinScale nu cstar gamma t (m j) ∧
      ∀ k : ℤ, m j ≤ k → S k j ≤ displacementMinScale nu cstar gamma t k) ∧
    (∫⁻ j, ENNReal.ofReal ((3 : ℝ) ^ (m j)) ^ q ∂μ) ≤
      ENNReal.ofReal (2187 / 2 * C ^ (2 : ℕ) * L) ^ q := by
  intro L m
  have hL : 0 < L := by
    dsimp only [L]
    have := zero_lt_one.trans_le hK
    have := intrinsicScale_pos hnu hcstar hg ht
    positivity
  have hq' : 1 ≤ 2 * q := by linarith only [hq]
  have hmeas : Measurable m := measurable_confinementScale hmS L
  have hm := ae_isConfinementScale_confinementScale μ hmS (zero_le_one.trans hC) hq' hL hmom
  refine ⟨hmeas, ?_, lintegral_three_zpow_isConfinementScale_rpow_le μ hmS hS hL hmeas hm hC hq hmom⟩
  filter_upwards [hm] with j hj
  refine ⟨hj, ?_, confinement_gate hnu hcstar hg hg1 hgc ht hK hc hcK (fun k => hS k j) hj⟩
  apply Int.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).2
  rw [← Real.log_zpow (3 : ℝ) (m j)]
  exact Real.log_le_log hL (le_three_zpow_of_isConfinementScale' le_rfl hj)

end SpontaneousStochasticity.Threshold
