module

public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.tau_properties
import QuenchedIntermittency.Moments.Scales.Residue.Main

/-! # Comparison of the two scales in Proposition 6.3

The localized windows have scale `l' + 2`. This scale and the original window scale
`l` belong to one residue. The bound uses Lemma 5.5(a) at their common residue.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Window

private theorem qiwinlowB_depth_bound {C p γ h : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hh : 1 ≤ h) (hrange : p ≤ (γ * h) ^ (-(1 / 2 : ℝ))) (hγh : 0 < γ * h)
    (hsmall : γ * h ^ 3 ≤ 1) :
    γ * p * ((max (2 : ℤ) ⌈C * p / h⌉ : ℤ) : ℝ) * h ≤ (C + 2) / h := by
  have hh0 : 0 < h := by linarith
  have hsqrt : p * Real.sqrt (γ * h) ≤ 1 := by
    rwa [Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hγh)] at hrange
  have hp2 : p ^ 2 * γ * h ≤ 1 := by
    calc
      _ = (p * Real.sqrt (γ * h)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγh.le]; ring
      _ ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (by rwa [abs_of_nonneg (by positivity)])
  have hph : γ * p * h * h ≤ 1 := by
    have H := mul_le_mul hp2 hsmall (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith only [H]
  have hK : ((max (2 : ℤ) ⌈C * p / h⌉ : ℤ) : ℝ) ≤ 2 + C * p / h := by
    push_cast
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((Int.ceil_lt_add_one _).le.trans (by linarith))
  calc
    _ ≤ γ * p * (2 + C * p / h) * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) hh0.le
    _ = (2 * (γ * p * h * h) + C * (p ^ 2 * γ * h)) / h := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hh0.le
      linarith only [hph, mul_le_mul_of_nonneg_left hp2 hC]

/-- Step 4 of Proposition 6.3. The structure function of the full window is at most `exp (p / 2)`
times that of the inner window, uniformly on the admissible range. -/
theorem qiwinlowB_scale (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (C₆ : ℝ) (hC₆ : 10 ≤ C₆) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
          IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ l : ℤ,
          let h := blockLength κ γ
          let K : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉
          ∀ (hl' : n + 2 ≤ l - K * h) (hl : n + 2 ≤ l),
            structureFn M e' p l n hl ≤
              ENNReal.ofReal (Real.exp (p / 2)) * structureFn M e' p (l - K * h) n hl' := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨c, C, hc, hc1, hC, H⟩ := Moments.qiscaleA_residue d hd cstar hcstar κ hκ
  let D := (C₆ + 2) * (Real.log 3 / 2 + C)
  obtain ⟨γ₁, hγ₁, -, H₁⟩ :=
    Range.exists_block_length_threshold hκ.1 (max 1 (4 * D)) zero_lt_one 3 zero_lt_one
  obtain ⟨γ₂, hγ₂, -, H₂⟩ :=
    Range.exists_block_length_threshold hκ.1 0 (a := 1 / 2) (by norm_num) 0
      (c' := (4 * C)⁻¹) (by positivity)
  refine ⟨c, hc, hc1, fun Cmol hmol ↦ ?_⟩
  obtain ⟨γflat, hγflat, hγflat1, H⟩ := H Cmol hmol
  refine ⟨min γflat (min γ₁ γ₂), lt_min hγflat (lt_min hγ₁ hγ₂),
    (min_le_left _ _).trans hγflat1, ?_⟩
  intro γ hγ hsmall M hM hR p hp hpmax n hρ e' he' l h K hl' hl
  have hh0 : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hhcast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg hh0
  have hhreal : ((h.toNat : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast hhcast
  obtain ⟨hhD, hγh⟩ := H₁ γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    h.toNat hhcast
  obtain ⟨-, hγsq⟩ := H₂ γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
    h.toNat hhcast
  rw [hhreal, Real.rpow_one, Real.rpow_ofNat] at hγh
  rw [hhreal] at hhD
  have hh1 : (1 : ℝ) ≤ h := (le_max_left _ _).trans hhD
  have hhpos : 0 < h := by exact_mod_cast (zero_lt_one.trans_le hh1)
  have hhrealpos : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hDsmall : D / (h : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hhrealpos]
    linarith only [(le_max_right _ _).trans hhD]
  have hγs : C * Real.sqrt γ ≤ 1 / 4 := by
    rw [Real.sqrt_eq_rpow]
    simp only [Real.rpow_zero, mul_one] at hγsq
    calc
      _ ≤ C * (4 * C)⁻¹ := mul_le_mul_of_nonneg_left hγsq (by positivity)
      _ = _ := by field_simp
  have hp0 : 0 < p := by linarith
  have hdepth := qiwinlowB_depth_bound (show 0 ≤ C₆ by linarith) hp0.le hγ.le hh1
    (hpmax.trans (mul_le_of_le_one_left (by positivity) hc1)) (mul_pos hγ hhrealpos) hγh
  let m₁ := l - K * h
  have hK : 0 ≤ K := zero_le_two.trans (le_max_left _ _)
  let r := ((m₁ - (n + 2)) % h).toNat
  let b₁ := ((m₁ - (n + 2)) / h).toNat
  let b := b₁ + K.toNat
  have hr0 : (r : ℤ) = (m₁ - (n + 2)) % h :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hhpos.ne')
  have hr : (r : ℤ) < h := hr0 ▸ Int.emod_lt_of_pos _ hhpos
  have hb₁ : (b₁ : ℤ) = (m₁ - (n + 2)) / h :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hl') hhpos.le)
  have hb : (b : ℤ) = b₁ + K := by
    simp only [b, Nat.cast_add, Int.toNat_of_nonneg hK]
  have hm₁ : m₁ = n + 2 + r + b₁ * h := by
    rw [hr0, hb₁]
    have hm := Int.emod_add_mul_ediv (m₁ - (n + 2)) h
    linarith only [hm, mul_comm h ((m₁ - (n + 2)) / h)]
  have hm : l = n + 2 + r + b * h := by
    rw [hb, add_mul, ← add_assoc, ← hm₁]
    dsimp [m₁]
    ring
  obtain ⟨hs₁, hs₁top, hs, hstop, hlog⟩ :=
    H γ hγ (hsmall.trans (min_le_left _ _)) M hM hR p hp hpmax n hρ e' he'
      r hr b₁ b (Nat.le_add_right _ _) m₁ l hl' hl hm₁ hm
  let S := (structureFn M e' p l n hl).toReal
  let S₁ := (structureFn M e' p m₁ n hl').toReal
  have hS0 : 0 < S := ENNReal.toReal_pos hs.ne' hstop.ne
  have hS₁0 : 0 < S₁ := ENNReal.toReal_pos hs₁.ne' hs₁top.ne
  have hgap : l - m₁ = K * h := by dsimp [m₁]; ring
  have hgapR : ((l - m₁).toNat : ℝ) = (K : ℝ) * h := by
    exact_mod_cast (Int.toNat_of_nonneg (hgap ▸ mul_nonneg hK hhpos.le)).trans hgap
  have hbR : (b : ℝ) - (b₁ : ℝ) = (K : ℝ) := by
    have hb' : (b : ℝ) = (b₁ : ℝ) + (K : ℝ) := by exact_mod_cast hb
    linarith only [hb']
  have ht := ((tau_properties cstar hcstar γ ⟨hγ,
    hsmall.trans ((min_le_left _ _).trans hγflat1)⟩ M.nu M.nu_pos).2.1 m₁ (l - m₁).toNat).2
  rw [hgapR] at ht
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hA : growthExponent d p ≤ p ^ 2 / 2 := by
    have h := (Range.growth_exponent_bounds (d := (d : ℝ)) hp (by exact_mod_cast hd)).2.1
    unfold growthExponent
    linarith only [h, sq_nonneg p]
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hclock := (mul_le_mul_of_nonneg_left ht hA0).trans
    (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [hbR] at hlog
  have hterm : C * (K : ℝ) * p ^ 2 * γ ≤ C * p * ((C₆ + 2) / h) := by
    have hK' : (0 : ℝ) ≤ K := Int.cast_nonneg hK
    have hlow : γ * p * (K : ℝ) ≤ γ * p * (K : ℝ) * h :=
      le_mul_of_one_le_right (by positivity) hh1
    have := mul_le_mul_of_nonneg_left (hlow.trans hdepth) (show 0 ≤ C * p by positivity)
    convert this using 1; ring
  have hfirst :
      p ^ 2 / 2 * (Real.log 3 * γ * ((K : ℝ) * h)) ≤
        p * (Real.log 3 / 2) * ((C₆ + 2) / h) := by
    have := mul_le_mul_of_nonneg_left hdepth (show 0 ≤ p * (Real.log 3 / 2) by positivity)
    convert this using 1; ring
  have htotal : Real.log (S / S₁) ≤ p / 2 := by
    have hlast := mul_le_mul_of_nonneg_left hDsmall hp0.le
    have hfirst' := mul_le_mul_of_nonneg_left hγs hp0.le
    have hsplit : p * (D / (h : ℝ)) =
        p * (Real.log 3 / 2) * ((C₆ + 2) / h) + C * p * ((C₆ + 2) / h) := by
      dsimp only [D]
      ring
    rw [hsplit] at hlast
    change |Real.log (S / S₁) - _| ≤ _ at hlog
    linarith only [(abs_le.1 hlog).2, hclock, hterm, hfirst, hlast, hfirst']
  have hratio := (Real.log_le_iff_le_exp (div_pos hS0 hS₁0)).1 htotal
  have hreal := (div_le_iff₀ hS₁0).1 hratio
  rw [← ENNReal.ofReal_toReal hstop.ne, ← ENNReal.ofReal_toReal hs₁top.ne,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hreal

end QuenchedIntermittency.Window
