module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.Defs.admissibleRange
import QuenchedIntermittency.Frozen.structureFn_scale_comparison
import QuenchedIntermittency.Window.Lower.Main.Scale

/-! # The change of scale, uniformly in the constant of the depth

`sections/11-increments.tex:56` (Step 4 of the proof of Proposition 11.2). The constant `K` of the depth of
the inner window depends on `θ`, but the range of `p` may not. The scale comparison of *Quenched
intermittency* at the constant `10` is iterated `m` times, where `K ≤ 10 m`, and the structure function is
almost monotone. -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal

/-- The depth at the constant `K ≤ 10 m` is at most `m` times the depth at the constant `10`. -/
private theorem depth_le_mul {K x : ℝ} {m : ℕ} (hK : K ≤ 10 * m) (hm : 1 ≤ m) (hx : 0 ≤ x) :
    max 2 ⌈K * x⌉ ≤ (m : ℤ) * max 2 ⌈10 * x⌉ := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  refine max_le ?_ (Int.ceil_le.2 ?_)
  · nlinarith [le_max_left (2 : ℤ) ⌈10 * x⌉]
  · push_cast
    calc K * x ≤ 10 * m * x := mul_le_mul_of_nonneg_right hK hx
      _ = m * (10 * x) := by ring
      _ ≤ m * max 2 (⌈10 * x⌉ : ℝ) :=
        mul_le_mul_of_nonneg_left ((Int.le_ceil _).trans (le_max_right _ _)) (Nat.cast_nonneg _)

/-- Iterating a comparison over `m` equal steps. -/
private theorem le_pow_mul_of_steps {S : ℤ → ℝ≥0∞} {a : ℝ≥0∞} {b H : ℤ} (hH : 0 ≤ H)
    (h : ∀ s, b ≤ s → S (s + H) ≤ a * S s) (m : ℕ) : S (b + m * H) ≤ a ^ m * S b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show b + ((m + 1 : ℕ) : ℤ) * H = b + m * H + H by push_cast; ring, pow_succ', mul_assoc]
    exact (h _ (le_add_of_nonneg_right (by positivity))).trans (mul_le_mul_right ih a)

/-- **The change of scale.** The range constant `c` depends only on the data; the loss `J` depends also on the
constant `K₆` of the depth. -/
theorem exists_window_scale_jump (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ K₆ : ℝ, ∃ J : ℝ, 1 ≤ J ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / blockLength κ γ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (l l' : ℤ) (hl' : n + 2 ≤ l') (hl : n + 2 ≤ l),
        l = l' + max 2 ⌈K₆ * p / (blockLength κ γ : ℝ)⌉ * blockLength κ γ →
        structureFn M e' p l n hl ≤ ENNReal.ofReal (J ^ p) * structureFn M e' p l' n hl' := by
  obtain ⟨c₁, hc₁, hc₁1, H₁⟩ := QuenchedIntermittency.Window.qiwinlowB_scale d hd cstar hcstar κ hκ 10 le_rfl
  obtain ⟨C, c₂, hC, hc₂, H₂⟩ := QuenchedIntermittency.structureFn_scale_comparison d hd cstar hcstar κ hκ
  obtain ⟨γ₁, hγ₁, hγ₁', H₁⟩ := H₁ 1 zero_le_one
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ 1 zero_le_one
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂.1, (min_le_left _ _).trans hc₁1, fun K₆ ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max 1 (K₆ / 10) ≤ m := exists_nat_ge _
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hK : K₆ ≤ 10 * m := by linarith only [(le_max_right 1 (K₆ / 10)).trans hm]
  have hexp : 1 ≤ Real.exp (m / 2) := Real.one_le_exp (by positivity)
  refine ⟨2 * C * Real.exp (m / 2), by nlinarith, min γ₁ γ₂, lt_min hγ₁ hγ₂.1, ?_⟩
  intro γ hγ hle M hM hR p hp hpc n hmol e' he' l l' hl' hl hgap
  have hh : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hhR : (0 : ℝ) ≤ blockLength κ γ := Int.cast_nonneg hh
  have hpow : 0 ≤ (γ * blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hp0 : 0 < p := by linarith only [hp]
  let H : ℤ := max 2 ⌈10 * p / (blockLength κ γ : ℝ)⌉ * blockLength κ γ
  have hH : 0 ≤ H := mul_nonneg (le_max_of_le_left (by norm_num)) hh
  let S (k : ℤ) : ℝ≥0∞ := if hk : n + 2 ≤ k then structureFn M e' p k n hk else 0
  have hS {k : ℤ} (hk : n + 2 ≤ k) : S k = structureFn M e' p k n hk := dite_eq_left hk
  have hsteps := le_pow_mul_of_steps (S := S) (a := ENNReal.ofReal (Real.exp (p / 2))) (b := l') hH
    (fun s hs ↦ by
      have h := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hR p hp
        (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow)) n hmol e' he' (s + H)
      dsimp only at h
      have hs' : s + H - H = s := by ring
      have h := h (by change n + 2 ≤ s + H - H; omega) (by omega)
      rw [hS (by omega : n + 2 ≤ s + H)]
      refine h.trans_eq (congrArg _ ?_)
      rw [← hS]
      exact congrArg S hs') m
  have hmH : 0 ≤ (m : ℤ) * H := by positivity
  have hmono := (H₂ (min c₁ c₂) ⟨lt_min hc₁ hc₂.1, min_le_right _ _⟩ γ p
    ⟨hγ, hle.trans (min_le_right _ _), hp, hpc⟩ M hM hR n hmol e' he').2.2 l (l' + m * H) hl (by
      rw [hgap]
      refine add_le_add_right ?_ _
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hh
      simpa only [mul_div_assoc] using depth_le_mul hK hm1 (div_nonneg hp0.le hhR))
  rw [← hS (by omega : n + 2 ≤ l' + m * H)] at hmono
  rw [← hS hl']
  refine hmono.trans ((mul_le_mul_right hsteps _).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow zero_le_two (by positivity),
    ← Real.exp_nat_mul, ← Real.exp_mul, show (m : ℝ) * (p / 2) = m / 2 * p by ring]
  gcongr
  exact Real.self_le_rpow_of_one_le one_le_two (by linarith only [hp])

end ScalarMultifractal
