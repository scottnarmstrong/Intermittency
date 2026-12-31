module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.Floor
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.Window

/-! # The depth of the inner scale

`sections/12-order.tex:494-496` (Step 8.4). The depth `k_in - 2 = max (2 h) ⌈C₆ p⌉`, with
`C₆ = max 10 ((2 / d) log₃ (400 d C₅))`, is large enough for the number of the local windows and small enough
for the scale inequality to lose only a factor `C ^ p`. The last fact uses the bounds of Step 8.1 at all
orders `p ≤ Λ γ ^ (-1/2)`, for which the rate is at most `C √γ`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

/-- The constant `C₆ = max 10 ((2 / d) log₃ (400 d C₅))` of Step 8.4. -/
@[expose] noncomputable def windowDepthConst (d : ℕ) (C₅ : ℝ) : ℝ :=
  max 10 (2 / (d : ℝ) * Real.logb 3 (400 * d * C₅))

theorem ten_le_windowDepthConst (d : ℕ) (C₅ : ℝ) : 10 ≤ windowDepthConst d C₅ := le_max_left _ _

/-- The number of local windows beats the second moments: `X (d C₅) ^ p ≤ 3 ^ (d K)`. -/
theorem windowDepth_count {d : ℕ} (hd : 1 ≤ d) {C₅ X h p : ℝ} (hC₅ : 1 ≤ C₅) (hX : 0 < X) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hXh : Real.logb 3 X ≤ h) {K : ℤ} (h₁ : 2 * h ≤ K) (h₂ : windowDepthConst d C₅ * p ≤ K) :
    X * (d * C₅) ^ p ≤ ((3 : ℝ) ^ K) ^ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  have hD : 0 < d * C₅ := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = Real.logb 3 (400 * d * C₅) := ⟨_, rfl⟩
  have hy' : (3 : ℝ) ^ y = 400 * d * C₅ := by
    rw [hy, Real.rpow_logb three_pos (by norm_num) (by positivity)]
  have hX' : X = (3 : ℝ) ^ Real.logb 3 X := (Real.rpow_logb three_pos (by norm_num) hX).symm
  have hle : (d * C₅) ^ p ≤ (3 : ℝ) ^ (y * p) := by
    rw [Real.rpow_mul three_pos.le, hy']
    refine Real.rpow_le_rpow hD.le ?_ hp
    rw [mul_assoc]
    exact le_mul_of_one_le_left hD.le (by norm_num)
  have hC₆ : 2 * y ≤ d * windowDepthConst d C₅ := by
    have h : 2 / (d : ℝ) * y ≤ windowDepthConst d C₅ := hy ▸ le_max_right _ _
    have h' := mul_le_mul_of_nonneg_left h hd0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hd0.ne'] at h'
  have hexp : Real.logb 3 X + y * p ≤ K * d := by
    have e₁ := mul_le_mul_of_nonneg_right hC₆ hp
    have e₂ := mul_le_mul_of_nonneg_left h₂ hd0.le
    have e₃ := mul_le_mul_of_nonneg_left h₁ hd0.le
    have e₄ : h ≤ d * h := le_mul_of_one_le_left hh hd1
    linarith only [e₁, e₂, e₃, e₄, hXh]
  calc X * (d * C₅) ^ p ≤ (3 : ℝ) ^ Real.logb 3 X * (3 : ℝ) ^ (y * p) := by rw [← hX']; gcongr
    _ = (3 : ℝ) ^ (Real.logb 3 X + y * p) := (Real.rpow_add three_pos _ _).symm
    _ ≤ (3 : ℝ) ^ ((K : ℝ) * d) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := by rw [Real.rpow_mul three_pos.le, Real.rpow_intCast, Real.rpow_natCast]

/-- **The scale inequality at the depth of the inner scale.** At the orders `p ≤ Λ γ ^ (-1/2)`, a change of
the depth by `s ≤ KB γ ^ (-1/2)` costs a factor `C ^ p` at most. -/
theorem exists_inviscid_jump_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {Λ KB : ℝ} (hΛ : 0 < Λ) (hKB : 0 ≤ KB) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ N - 2,
        Real.sqrt γ * s ≤ KB →
        inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (C ^ p) * inviscidStructureFn M e' p (N - s) (by omega) := by
  obtain ⟨Creg, hCreg, H⟩ := orderWide_scale_floor d hd cstar hcstar
  obtain ⟨C, hC, γ₀, hγ₀, H⟩ := H 1 one_pos Λ hΛ 10 le_rfl (by norm_num)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + 1) * (Creg * (1 + Real.log 3 * (2 * Λ))) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  refine ⟨C * (3 : ℝ) ^ (A * KB), γ₀, one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by norm_num) (by positivity)), hγ₀, ?_⟩
  intro γ hγ hle M hM hR e' he p hp N hN s hs0 hs hsK
  have hp0 : 0 ≤ p := zero_le_two.trans hp.1
  refine ((H γ hγ hle M hM hR e' he).2 p hp N hN s hs0 hs).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul three_pos.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
  have hr := (orderFloorRate_bounds (q := p / (1 - 2 / (10 : ℕ))) (Q := 2 * Λ) hCreg one_pos hγ
    (div_nonneg hp0 (by norm_num)) (by
      have h := hp.2
      norm_num
      linarith only [h, hp0])).2.1
  rw [← hA] at hr
  have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  calc p * orderFloorRate Creg 1 γ (p / (1 - 2 / (10 : ℕ))) * s ≤ p * (A * Real.sqrt γ) * s := by gcongr
    _ = p * A * (Real.sqrt γ * s) := by ring
    _ ≤ p * A * KB := by gcongr
    _ = A * KB * p := by ring

/-- **(e.ord7.floor) at the order two**, with one constant. -/
theorem exists_structureFn_two_floor (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cf γ₀ : ℝ, 1 ≤ Cf ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ ζ : Vec d, vecNorm ζ = 1 →
      ∀ (m k : ℤ) (hk : k + 2 ≤ m), structureFn M ζ 2 m k hk ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ (Cf * Real.sqrt γ * ((m - k : ℤ) : ℝ))) := by
  obtain ⟨Creg, hCreg, H⟩ := order_structureFn_floor d hd cstar hcstar
  obtain ⟨C, hC, γ₀, hγ₀, H⟩ := H 1 one_pos 1 one_pos
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + 1) * (Creg * (1 + Real.log 3 * 2)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  refine ⟨C ^ (2 : ℝ) + 2 * A, min γ₀ 1, (Real.one_le_rpow hC zero_le_two).trans
    (le_add_of_nonneg_right (by positivity)), lt_min hγ₀ one_pos, ?_⟩
  intro γ hγ hle M hM hR ζ hζ m k hk
  have h₁ : 1 ≤ γ ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ (hle.trans (min_le_right _ _)) (by norm_num)
  refine ((H γ hγ (hle.trans (min_le_left _ _)) 2 ⟨le_rfl, by linarith only [h₁]⟩ M hM hR ζ hζ).1 m k hk).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hr := (orderFloorRate_bounds (q := 2) (Q := 2) hCreg one_pos hγ zero_le_two
    (by linarith only [h₁])).2.1
  rw [← hA] at hr
  have hmk : (0 : ℝ) ≤ (m : ℝ) - k := by
    have : ((k + 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hk
    push_cast at this
    linarith only [this]
  have hC2 : 0 ≤ C ^ (2 : ℝ) := by positivity
  refine mul_le_mul (le_add_of_nonneg_right (by positivity)) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by positivity) (by positivity)
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ hmk
  have h₂ : 0 ≤ C ^ (2 : ℝ) * Real.sqrt γ := by positivity
  linarith only [hr, h₂]

end QuenchedIntermittency.OrderLocalWindow
