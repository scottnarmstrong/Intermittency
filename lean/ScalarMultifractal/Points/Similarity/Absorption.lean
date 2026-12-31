module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The number of scales in the absorption

Source: `sections/08-points.tex:50-56` (Steps 4 and 5 of the proof of Proposition 8.1). With `k = ⌈β log₃ (N + 3)⌉`
and `β` large, the multiple of the masses on the right side of the main inequality is at most one half, and all the
other factors are at most powers of `N + 3`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Points

/-- The number of scales `k = ⌈β log₃ (N + 3)⌉`. -/
private theorem exists_scales {β : ℝ} (hβ : 0 ≤ β) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, 2 * k ≤ N ∧
    ((N : ℝ) + 3) ^ β ≤ (3 : ℝ) ^ (k : ℝ) ∧ (3 : ℝ) ^ (k : ℝ) ≤ 3 * ((N : ℝ) + 3) ^ β := by
  have hlim : ∀ᶠ N : ℕ in atTop, β * Real.logb 3 ((N : ℝ) + 3) + 1 ≤ (N : ℝ) / 2 := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto h1).def
      (show 0 < (4 * (β / Real.log 3 + 1))⁻¹ by positivity)
    filter_upwards [h2, eventually_ge_atTop 8] with N hN h8
    have h8' : (8 : ℝ) ≤ N := by exact_mod_cast h8
    have hlog : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
    simp only [Function.comp_apply, id, Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) + 3)]
      at hN
    have hb : 0 ≤ β / Real.log 3 := by positivity
    have h3 : (β / Real.log 3 + 1) * Real.log ((N : ℝ) + 3) ≤ ((N : ℝ) + 3) / 4 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hN
      linarith
    have e : β * Real.logb 3 ((N : ℝ) + 3) = β / Real.log 3 * Real.log ((N : ℝ) + 3) := by
      rw [Real.logb]; ring
    rw [e]
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlim
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h := hN₀ N hN
  have hX : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have h0 : 0 ≤ β * Real.logb 3 ((N : ℝ) + 3) :=
    mul_nonneg hβ (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have e : ((N : ℝ) + 3) ^ β = (3 : ℝ) ^ (β * Real.logb 3 ((N : ℝ) + 3)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hX]
  refine ⟨⌈β * Real.logb 3 ((N : ℝ) + 3)⌉₊, ?_, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one h0).le.trans h
    have h2 : 2 * ((⌈β * Real.logb 3 ((N : ℝ) + 3)⌉₊ : ℕ) : ℝ) ≤ N := by linarith
    exact_mod_cast h2
  · rw [e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · rw [e, show (3 : ℝ) * (3 : ℝ) ^ (β * Real.logb 3 ((N : ℝ) + 3)) =
      (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (β * Real.logb 3 ((N : ℝ) + 3)) by rw [Real.rpow_one], ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.ceil_lt_add_one h0).le])

/-- The coefficient of the masses: with `y = N₀ + k + 3 ≤ 2X` it is at most a constant over `X = N + 3`. -/
private theorem coefficient_le {q A C X x y s κ β : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hC : 0 ≤ C) (hX : 1 ≤ X) (hx : 0 ≤ x)
    (hxX : x ≤ X) (hy : 0 ≤ y) (hyX : y ≤ 2 * X) (hs : 0 < s) (hκ : X ^ β ≤ κ) (hβ : β = 48 + 1 / q) :
    (A * x ^ 24 * s⁻¹) ^ q * (C * (A * y ^ 24 * s * κ⁻¹)) ^ q ≤ (C * A ^ 2 * 2 ^ 24) ^ q * X⁻¹ := by
  have hX0 : 0 < X := by linarith
  have hκ0 : 0 < κ := (Real.rpow_pos_of_pos hX0 β).trans_le hκ
  have h1 : A * x ^ 24 * s⁻¹ * (C * (A * y ^ 24 * s * κ⁻¹)) ≤ C * A ^ 2 * 2 ^ 24 * X ^ (-(1 / q)) := by
    have e1 : A * x ^ 24 * s⁻¹ * (C * (A * y ^ 24 * s * κ⁻¹)) = C * A ^ 2 * (x ^ 24 * y ^ 24) * κ⁻¹ := by
      field_simp
    have e2 : X ^ (-(1 / q)) = X ^ 48 * (X ^ β)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hX0.le, ← Real.rpow_add hX0, hβ]
      congr 1; push_cast; ring
    rw [e1, e2]
    calc C * A ^ 2 * (x ^ 24 * y ^ 24) * κ⁻¹ ≤ C * A ^ 2 * (X ^ 24 * (2 * X) ^ 24) * (X ^ β)⁻¹ := by gcongr
      _ = _ := by rw [mul_pow]; ring
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) h1 hq.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le,
    show -(1 / q) * q = -1 by field_simp, Real.rpow_neg_one]

/-- **The choice of the number of scales.** The exponent `L` and the threshold depend only on `d`, `q`, `A`, `C`. -/
theorem exists_absorption (d : ℕ) {q A C : ℝ} (hq : 0 < q) (hq2 : q ≤ 1 / 2) (hA : 0 ≤ A) (hC : 0 < C) :
    ∃ (L : ℝ) (N₁ : ℕ), 0 ≤ L ∧ ∀ N : ℕ, N₁ ≤ N → ∃ k : ℕ, 2 * k ≤ N ∧ ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 / 4 →
      ∀ N₀ : ℕ, N₀ ≤ N → N ≤ N₀ + k →
      C * 9 ^ d * ((A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q *
        (C * (A * ((N₀ : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N₀) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q) ≤ 1 / 2 ∧
      (3 : ℝ) ^ (γ * q * N) * (2 * (C * (A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q *
        (3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2))))) ≤ ((N : ℝ) + 3) ^ L ∧
      (3 : ℝ) ^ (γ * q * N) * (3 * (C * (3 : ℝ) ^ (-((1 - q) * N₀)))) ≤
        ((N : ℝ) + 3) ^ L * (3 : ℝ) ^ (-(3 / 8 * (N : ℝ))) := by
  set β : ℝ := 48 + 1 / q with hβ
  have hβ0 : 0 ≤ β := by positivity
  obtain ⟨N₂, H⟩ := exists_scales hβ0
  set c₁ : ℝ := 2 * (C * 9 ^ d * (C * A ^ 2 * 2 ^ 24) ^ q) with hc₁
  set c₂ : ℝ := 3 * (2 * C * A ^ q * (3 : ℝ) ^ (6 * (d : ℝ))) with hc₂
  set L : ℝ := β + 24 * q + 2 * d * β + 1 with hL
  refine ⟨L, max N₂ (max ⌈c₁⌉₊ (max ⌈c₂⌉₊ ⌈9 * C⌉₊)), by positivity, fun N hN ↦ ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN2, hN3, hN4, hN5⟩ := hN
  obtain ⟨k, hk, hk1, hk2⟩ := H N hN2
  refine ⟨k, hk, fun {γ} hγ hγ4 N₀ h0 h1 ↦ ?_⟩
  set X : ℝ := (N : ℝ) + 3 with hX
  have hN0 := Nat.cast_nonneg (α := ℝ) N
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXc₁ : c₁ ≤ X := (Nat.le_ceil _).trans (by rw [hX]; exact_mod_cast (by omega : ⌈c₁⌉₊ ≤ N + 3))
  have hXc₂ : c₂ ≤ X := (Nat.le_ceil _).trans (by rw [hX]; exact_mod_cast (by omega : ⌈c₂⌉₊ ≤ N + 3))
  have hXc₃ : 9 * C ≤ X := (Nat.le_ceil _).trans (by rw [hX]; exact_mod_cast (by omega : ⌈9 * C⌉₊ ≤ N + 3))
  have h0' : (N₀ : ℝ) ≤ N := by exact_mod_cast h0
  have h1' : (N : ℝ) - N₀ ≤ k := by
    have : (N : ℝ) ≤ N₀ + k := by exact_mod_cast h1
    linarith
  have hk' : 2 * (k : ℝ) ≤ N := by exact_mod_cast hk
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hN00 := Nat.cast_nonneg (α := ℝ) N₀
  have hγq : γ * q ≤ 1 / 8 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h := coefficient_le (q := q) (A := A) (C := C) (X := X) (x := (N₀ : ℝ) + 3) (y := (N₀ : ℝ) + k + 3)
      (s := (3 : ℝ) ^ (γ * N₀)) (κ := (3 : ℝ) ^ (k : ℝ)) (β := β) hq hA hC.le hX1 (by positivity) (by linarith)
      (by positivity) (by linarith) (by positivity) hk1 hβ
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    calc _ ≤ C * 9 ^ d * ((C * A ^ 2 * 2 ^ 24) ^ q * X⁻¹) := by gcongr
      _ = c₁ * X⁻¹ / 2 := by rw [hc₁]; ring
      _ ≤ X * X⁻¹ / 2 := by gcongr
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hX0.ne']
  · have e1 : (A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q ≤ A ^ q * X ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N₀)) := by
      calc _ ≤ (A * X ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q := by gcongr; linarith
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hX0.le, ← Real.rpow_mul (by norm_num)]
          congr 2
          ring
    have e2 : (3 : ℝ) ^ (γ * q * N) * (3 : ℝ) ^ (-(γ * q * N₀)) ≤ 3 * X ^ β := by
      rw [← Real.rpow_add (by norm_num)]
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hk2
      have := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ γ * q)
      nlinarith
    have e3 : (3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2))) ≤ (3 : ℝ) ^ (6 * (d : ℝ)) * X ^ (2 * d * β) := by
      have h := Real.rpow_le_rpow (by positivity) hk2 (by positivity : (0 : ℝ) ≤ 2 * d)
      rw [← Real.rpow_mul (by norm_num), Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX0.le] at h
      calc _ = (3 : ℝ) ^ (4 * (d : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * (2 * d)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (3 : ℝ) ^ (4 * (d : ℝ)) * ((3 : ℝ) ^ (2 * (d : ℝ)) * X ^ (β * (2 * d))) := by gcongr
        _ = _ := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
            congr 2 <;> ring
    calc _ ≤ (3 : ℝ) ^ (γ * q * N) * (2 * (C * (A ^ q * X ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N₀))) *
          ((3 : ℝ) ^ (6 * (d : ℝ)) * X ^ (2 * d * β)))) := by gcongr
      _ = ((3 : ℝ) ^ (γ * q * N) * (3 : ℝ) ^ (-(γ * q * N₀))) * (2 * C * A ^ q * (3 : ℝ) ^ (6 * (d : ℝ))) *
          (X ^ (24 * q) * X ^ (2 * d * β)) := by ring
      _ ≤ (3 * X ^ β) * (2 * C * A ^ q * (3 : ℝ) ^ (6 * (d : ℝ))) * (X ^ (24 * q) * X ^ (2 * d * β)) := by gcongr
      _ = c₂ * (X ^ β * X ^ (24 * q) * X ^ (2 * d * β)) := by rw [hc₂]; ring
      _ ≤ X * (X ^ β * X ^ (24 * q) * X ^ (2 * d * β)) := by gcongr
      _ = _ := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, mul_comm]
          nth_rw 2 [← Real.rpow_one X]
          rw [← Real.rpow_add hX0]
  · have e2 : (3 : ℝ) ^ (γ * q * N) * (3 : ℝ) ^ (-((1 - q) * N₀)) ≤ (3 : ℝ) ^ (-(3 / 8 * (N : ℝ))) * (3 * X ^ β) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hk2 (by positivity))
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h2 := mul_le_mul_of_nonneg_left h1' (by linarith : 0 ≤ 1 - q)
      have h3 := mul_le_mul_of_nonneg_right hγq hN0
      have h4 := mul_le_mul_of_nonneg_right hq2 hN0
      have h5 := mul_nonneg hq.le hk0
      nlinarith
    have e3 : 9 * C * X ^ β ≤ X ^ L := by
      calc 9 * C * X ^ β ≤ X * X ^ β := by gcongr
        _ = X ^ (1 + β) := by rw [Real.rpow_add hX0 1 β, Real.rpow_one]
        _ ≤ X ^ L := Real.rpow_le_rpow_of_exponent_le hX1 (by
            rw [hL]
            have : 0 ≤ 24 * q + 2 * d * β := by positivity
            linarith)
    calc _ = 3 * C * ((3 : ℝ) ^ (γ * q * N) * (3 : ℝ) ^ (-((1 - q) * N₀))) := by ring
      _ ≤ 3 * C * ((3 : ℝ) ^ (-(3 / 8 * (N : ℝ))) * (3 * X ^ β)) := by gcongr
      _ = 9 * C * X ^ β * (3 : ℝ) ^ (-(3 / 8 * (N : ℝ))) := by ring
      _ ≤ _ := by gcongr

/-- The absorption of one half of a finite quantity. -/
theorem le_of_absorb {E T C a X b bd D : ℝ≥0∞} (hE : E ≠ ⊤) (hD : 1 ≤ D) (hb : C * D * (T * b) ≤ 1 / 2)
    (h : E ≤ T * (C * (a * X + b * (D * E + bd))) + bd) : E ≤ 2 * (C * T * a) * X + 3 * bd := by
  have h1 : C * (T * b) ≤ 1 / 2 := le_trans (by
    calc C * (T * b) = C * 1 * (T * b) := by rw [mul_one]
      _ ≤ _ := by gcongr) hb
  have h2 : E ≤ (C * T * a * X + 1 / 2 * bd + bd) + 1 / 2 * E := by
    calc E ≤ _ := h
      _ = C * T * a * X + C * (T * b) * bd + bd + C * D * (T * b) * E := by ring
      _ ≤ _ := by gcongr
  have h3 : 1 / 2 * E ≠ ⊤ := ENNReal.mul_ne_top (by simp) hE
  have h4 : 1 / 2 * E ≤ C * T * a * X + 1 / 2 * bd + bd := by
    refine ENNReal.le_of_add_le_add_right h3 (le_trans (le_of_eq ?_) h2)
    rw [← add_mul, ENNReal.add_halves, one_mul]
  calc E = 2 * (1 / 2 * E) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (C * T * a * X + 1 / 2 * bd + bd) := by gcongr
    _ = 2 * (C * T * a) * X + (2 * (1 / 2)) * bd + 2 * bd := by ring
    _ = _ := by
        rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
        ring

end ScalarMultifractal.Points
