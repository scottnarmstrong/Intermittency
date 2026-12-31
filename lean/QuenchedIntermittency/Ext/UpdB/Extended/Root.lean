module

public import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
public import QuenchedIntermittency.Ext.UpdB.Extended.Smoothing
import IntermittentField.Ext.Scale.FaceGe
import QuenchedIntermittency.Ext.UpdB.Extended.Growth

/-!
# The root of the inviscid structure function

The real sequence `𝒮⁰_p(N) ^ (1 / p)` (`sections/12-order.tex:71-83`): at the orders `2 ≤ p ≤ γ ^ (-1 + δ)` it
is finite, nondecreasing, at least `3 / 4`, and at most a multiple of `3 ^ (N / 4)`. The smoothed sequence `F`
has the weight `3 ^ (-1 / 2)` instead of the weight `1 / 3` of the paper: then
`𝒮⁰_p(J + t) ≤ 3 ^ (t p / 2) F(J) ^ p`, which the factor `3 ^ (-(p + 1) t / 2)` of the multiscale Poincaré
inequality absorbs.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒮⁰_p(max N 2) ^ (1 / p)` as a real number. -/
@[expose] noncomputable def orderRoot (M : ABKModel d) (e' : Vec d) (p : ℝ) (N : ℕ) : ℝ :=
  (exexistSeq M e' p N).toReal ^ (1 / p)

/-- The weight `3 ^ (-1 / 2)` of the smoothed sequence. -/
@[expose] noncomputable def orderWeight : ℝ := (3 : ℝ) ^ (-(1 / 2) : ℝ)

theorem orderWeight_pos : 0 < orderWeight := Real.rpow_pos_of_pos (by norm_num) _

theorem orderWeight_lt_one : orderWeight < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem third_le_orderWeight : 1 / 3 ≤ orderWeight := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem orderGrowth_sq_mul_weight : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * orderWeight = 1 := by
  rw [orderWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  norm_num

theorem orderGrowth_mul_weight_lt_one : (3 : ℝ) ^ (1 / 4 : ℝ) * orderWeight < 1 := by
  rw [orderWeight, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- The smoothed sequence `F(J) = ∑_{t ≥ 0} 3 ^ (-t / 2) 𝒮⁰_p(J + t) ^ (1 / p)`. -/
@[expose] noncomputable def orderF (M : ABKModel d) (e' : Vec d) (p : ℝ) (J : ℕ) : ℝ :=
  orderSmooth orderWeight (orderRoot M e' p) J

/-- For every `c > 0` the orders `p ≤ γ ^ (-1 + δ)` satisfy `γ p ≤ c` for small `γ`. -/
theorem order_mul_le_of_small {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p : ℝ, p ≤ γ ^ (-1 + δ) → γ * p ≤ c := by
  refine ⟨c ^ δ⁻¹, by positivity, fun γ hγ hle p hp ↦ ?_⟩
  calc γ * p ≤ γ * γ ^ (-1 + δ) := mul_le_mul_of_nonneg_left hp hγ.le
    _ = γ ^ δ := by
        rw [mul_comm, ← Real.rpow_add_one hγ.ne']
        congr 1
        ring
    _ ≤ (c ^ δ⁻¹) ^ δ := Real.rpow_le_rpow hγ.le hle hδ.le
    _ = c := by rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]

/-- The lower threshold for the growth rate `b` of `e.ord1.apriori` is less than `1 / 4`, at the
orders `p ≤ γ ^ (-1 + δ)` and for small `γ`. -/
theorem order_threshold_lt {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p : ℝ, p ≤ γ ^ (-1 + δ) →
      max (C * Real.sqrt γ) (C * Real.log 3 * γ * p / 2) < 1 / 4 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨γ₁, hγ₁, HS⟩ := order_mul_le_of_small hδ
    (show 0 < 1 / (4 * (C * Real.log 3)) by positivity)
  refine ⟨min γ₁ ((1 / (8 * C)) ^ 2), by positivity, fun γ hγ hle p hp ↦ max_lt ?_ ?_⟩
  · have h := Real.sqrt_le_sqrt (hle.trans (min_le_right ..))
    rw [Real.sqrt_sq (by positivity)] at h
    calc C * Real.sqrt γ ≤ C * (1 / (8 * C)) := mul_le_mul_of_nonneg_left h hC.le
      _ = 1 / 8 := by field_simp
      _ < 1 / 4 := by norm_num
  · calc C * Real.log 3 * γ * p / 2 = C * Real.log 3 * (γ * p) / 2 := by ring
      _ ≤ C * Real.log 3 * (1 / (4 * (C * Real.log 3))) / 2 := by
          have := mul_le_mul_of_nonneg_left (HS γ hγ (hle.trans (min_le_left ..)) p hp)
            (by positivity : 0 ≤ C * Real.log 3)
          linarith only [this]
      _ = 1 / 8 := by field_simp; norm_num
      _ < 1 / 4 := by norm_num

/-- The bounds for `𝒮⁰_p(N) ^ (1 / p)` at the orders `2 ≤ p ≤ γ ^ (-1 + δ)`. -/
theorem orderRoot_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 →
        (∀ N, exexistSeq M e' p N = ENNReal.ofReal (orderRoot M e' p N ^ p)) ∧
        Monotone (orderRoot M e' p) ∧ (∀ N, 3 / 4 ≤ orderRoot M e' p N) ∧
        ∀ N, orderRoot M e' p N ≤ K * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ N := by
  obtain ⟨Creg, hCreg, γ₁, hγ₁, HG⟩ := order_structureFn_growth d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HM⟩ := order_exexistSeq_monotone d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HF⟩ := scale_face d hd cstar hcstar
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨γ₄, hγ₄, HS⟩ := order_threshold_lt hδ.1 hC₀
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, ?_⟩
  intro γ hγ hle p hp
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hb := HS γ hγ hle₄ p hp.2
  obtain ⟨K, hK, HG⟩ := HG γ hγ hle₁ p hp.1 (1 / 4) hb (by norm_num)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K * 3, by linarith only [hK], fun M hM hrot e' he ↦ ?_⟩
  have hmono := HM γ hγ hle₂ M hM hrot e' he p hp₁
  have hup (N : ℕ) := (HG M hM hrot e' he).2 (max (N : ℤ) 2) (le_max_right ..)
  have hlow (N : ℕ) := (HF γ hγ hle₃ M hM hrot e' he p hp₁).2 (max (N : ℤ) 2) (le_max_right ..)
  have hfin (N : ℕ) : exexistSeq M e' p N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup N)
  refine ⟨fun N ↦ ?_, fun a b hab ↦ ?_, fun N ↦ ?_, fun N ↦ ?_⟩
  · rw [orderRoot, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp₀.ne', Real.rpow_one,
      ENNReal.ofReal_toReal (hfin N)]
  · exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono (hfin b) (hmono hab))
      (by positivity)
  · have h := (ENNReal.ofReal_le_iff_le_toReal (hfin N)).1 (hlow N)
    calc (3 / 4 : ℝ) = ((3 / 4 : ℝ) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp₀.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hup N)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    have hN : ((max (N : ℤ) 2 : ℤ) : ℝ) ≤ N + 2 := by
      have : max (N : ℤ) 2 ≤ N + 2 := by omega
      exact_mod_cast this
    calc orderRoot M e' p N ≤ (K * (3 : ℝ) ^ (1 / 4 * p * ((max (N : ℤ) 2 : ℤ) : ℝ))) ^ (1 / p) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg h (by positivity)
      _ = K ^ (1 / p) * (3 : ℝ) ^ (1 / 4 * ((max (N : ℤ) 2 : ℤ) : ℝ)) := by
          rw [Real.mul_rpow hK₀.le (by positivity), ← Real.rpow_mul (by norm_num)]
          congr 2
          field_simp
      _ ≤ K * (3 * (3 : ℝ) ^ (1 / 4 * (N : ℝ))) := by
          refine mul_le_mul ?_ ?_ (by positivity) hK₀.le
          · exact (Real.rpow_le_rpow_of_exponent_le hK ((div_le_one hp₀).2 hp₁)).trans_eq
              (Real.rpow_one K)
          · rw [← Real.rpow_one_add' (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hN])
      _ = K * 3 * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ N := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_assoc]

end QuenchedIntermittency
