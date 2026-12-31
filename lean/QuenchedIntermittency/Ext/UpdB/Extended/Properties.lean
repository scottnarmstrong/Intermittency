module

public import Mathlib.Analysis.Convex.Function
public import QuenchedIntermittency.Ext.UpdB.Extended.Exponent
import IntermittentField.Frozen.inviscidStructureFn_two
import QuenchedIntermittency.Ext.UpdB.Extended.Convex
import QuenchedIntermittency.Ext.UpdB.Extended.Growth

/-!
# The exponent on the extended range and its bounds

`sections/12-order.tex:67-115`. From the joining inequality at the orders `2 ≤ p ≤ γ ^ (-1 + δ)`:
one function `ξ` gives the rate of `𝒮⁰_p(N)` and of `F(N) ^ p`; it is convex and continuous,
`ξ_p / p` is nondecreasing, and `γ p / 2 ≤ ξ_p` by `ξ_2 = γ`, while the growth bound of the update
gives `ξ_p ≤ p max (C √γ) (C log 3 γ p / 2) ≤ p / 4`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The orders `2 ≤ p ≤ γ ^ (-1 + δ)` are present for small `γ`. -/
theorem order_two_le_of_small {δ : ℝ} (hδ : δ < 1) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → 2 ≤ γ ^ (-1 + δ) := by
  have h₁ : -1 + δ < 0 := by linarith only [hδ]
  refine ⟨2 ^ (-1 + δ)⁻¹, by positivity, fun γ hγ hle ↦ ?_⟩
  have h := Real.rpow_le_rpow_of_nonpos hγ hle h₁.le
  rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h₁.ne, Real.rpow_one] at h

/-- The exponent on the extended range, from the joining inequality for all `δ`. -/
theorem order_exponent_of_join (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {B : ℕ}
    (hjoin : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ a b t : ℕ, 2 ≤ a → 2 ≤ b →
        (3 : ℝ) ^ a ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) ∨ (3 : ℝ) ^ b ≤ K ∨
          orderRoot M e' p (a + b + t) ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) *
            orderRoot M e' p (b + t) * orderF M e' p a + K) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ γA : ℝ, 0 < γA ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA → 2 ≤ γ ^ (-1 + δ) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∃ ξ : ℝ → ℝ,
        (∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)), ∀ e' : Vec d, vecNorm e' = 1 →
          (∀ N : ℕ, 3 / 4 ≤ orderRoot M e' p N ∧ orderRoot M e' p N ≤ orderF M e' p N ∧
            exexistSeq M e' p N = ENNReal.ofReal (orderRoot M e' p N ^ p)) ∧
          Tendsto (fun k : ℕ ↦ Real.logb 3 (orderRoot M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
            (𝓝 (ξ p)) ∧
          Tendsto (fun k : ℕ ↦ Real.logb 3 (orderF M e' p (k + 2) ^ p) / ((k : ℝ) + 2)) atTop
            (𝓝 (ξ p))) ∧
        (∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)), ∀ e' : Vec d, vecNorm e' = 1 →
          (∀ (N : ℤ) (hN : 2 ≤ N), 0 < inviscidStructureFn M e' p N hN ∧
            inviscidStructureFn M e' p N hN < ⊤) ∧
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξ p))) ∧
        ConvexOn ℝ (Set.Icc 2 (γ ^ (-1 + δ))) ξ ∧ ContinuousOn ξ (Set.Icc 2 (γ ^ (-1 + δ))) ∧
        MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 (γ ^ (-1 + δ))) ∧
        ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)), γ * p / 2 ≤ ξ p ∧
          ξ p ≤ min (p * max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * p / 2)) (p / 4) := by
  obtain ⟨Creg, hCreg, γ₁, hγ₁, HG⟩ := order_structureFn_growth d hd cstar hcstar
  refine ⟨Creg, hCreg, fun δ hδ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, HR⟩ := order_exists_rate d hd cstar hcstar hδ (hjoin δ hδ)
  obtain ⟨γ₃, hγ₃, HC⟩ := order_exponent_regular d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HS⟩ := order_threshold_lt hδ.1 (zero_lt_one.trans_le hCreg)
  obtain ⟨γ₅, hγ₅, HP⟩ := order_two_le_of_small hδ.2
  obtain ⟨γ₆, hγ₆, H₂⟩ := inviscidStructureFn_two d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (min γ₅ γ₆)), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅, hle₆⟩ := hle
  have hP := HP γ hγ hle₅
  refine ⟨hP, fun M hM hrot ↦ ?_⟩
  choose! ξ hξ using fun p hp ↦ HR γ hγ hle₂ p hp M hM hrot
  have hlim : ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)), ∀ e' : Vec d, vecNorm e' = 1 →
      (∀ (N : ℤ) (hN : 2 ≤ N), 0 < inviscidStructureFn M e' p N hN ∧
        inviscidStructureFn M e' p N hN < ⊤) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) := fun p hp e' he ↦ by
    obtain ⟨h₁, h₂, -⟩ := hξ p hp e' he
    have hpos (n : ℕ) : 0 < orderRoot M e' p n ^ p :=
      Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (h₁ n).1) p
    refine ⟨fun N hN ↦ ?_, h₂.congr fun k ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ N)
      rw [exexistSeq_eq M e' p hN rfl, (h₁ n).2.2]
      exact ⟨ENNReal.ofReal_pos.2 (hpos n), ENNReal.ofReal_lt_top⟩
    · rw [exexistSeq_eq M e' p (n := k + 2) _ (by push_cast; rfl), (h₁ _).2.2,
        ENNReal.toReal_ofReal (hpos _).le]
  have he : vecNorm (Pi.single 0 1 : Vec d) = 1 := by simp [vecNorm]
  obtain ⟨e, he'⟩ : ∃ e : Vec d, e = Pi.single 0 1 := ⟨_, rfl⟩
  rw [← he'] at he
  have hξ₀ (p : ℝ) (hp : p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ))) : 0 ≤ ξ p := by
    obtain ⟨h₁, h₂, -⟩ := hξ p hp e he
    have hp₀ : 0 < p := two_pos.trans_le hp.1
    refine order_rate_le_of_mul (u := fun _ ↦ 1) (b := fun _ ↦ (3 / 4 : ℝ) ^ (-p))
      (fun _ ↦ one_pos) (fun k ↦ Real.rpow_pos_of_pos
        ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (h₁ (k + 2)).1) p) (fun _ ↦ by positivity)
      (Eventually.of_forall fun k ↦ ?_) (order_tendsto_logb_const 1) h₂ (order_tendsto_logb_const _)
    rw [Real.rpow_neg (by norm_num), ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow (by norm_num) (h₁ _).1 hp₀.le
  obtain ⟨hconv, hmono, hcont⟩ := HC γ hγ hle₃ M hM hrot e he (γ ^ (-1 + δ)) ξ hξ₀
    (fun p hp ↦ (hlim p hp e he).1) (fun p hp ↦ (hlim p hp e he).2)
  have hξ₂ : ξ 2 = γ := by
    obtain ⟨_, _, -, -, H₂⟩ := H₂ γ hγ hle₆
    exact tendsto_nhds_unique (hlim 2 ⟨le_rfl, hP⟩ e he).2 (H₂ M hM hrot e he).2
  refine ⟨ξ, hξ, hlim, hconv, hcont, hmono, fun p hp ↦ ?_⟩
  have hp₀ : 0 < p := two_pos.trans_le hp.1
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * p / 2) := ⟨_, rfl⟩
  have hm₁ : m < 1 / 4 := hm ▸ HS γ hγ hle₄ p hp.2
  have hup : ξ p ≤ p * m := by
    by_contra h
    push Not at h
    have h' : m < ξ p / p := (lt_div_iff₀ hp₀).2 (by linarith only [h])
    obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_min h' (hm₁.trans (by norm_num : (1 / 4 : ℝ) < 1)))
    obtain ⟨K, hK, HG⟩ := HG γ hγ hle₁ p hp.1 b (hm ▸ hb₁) (hb₂.trans_le (min_le_right ..))
    have hle : ξ p ≤ b * p := by
      refine order_rate_le_of_mul (b := fun _ ↦ K)
        (v := fun k ↦ (3 : ℝ) ^ (b * p * ((k : ℝ) + 2)))
        (fun k ↦ ENNReal.toReal_pos ((hlim p hp e he).1 (k + 2) (by omega)).1.ne'
          ((hlim p hp e he).1 (k + 2) (by omega)).2.ne) (fun _ ↦ by positivity)
        (fun _ ↦ zero_lt_one.trans_le hK) (Eventually.of_forall fun k ↦ ?_) (hlim p hp e he).2
        (order_tendsto_logb_exp _) (order_tendsto_logb_const K)
      have h := (HG M hM hrot e he).2 (k + 2) (by omega)
      push_cast at h
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
    exact absurd ((div_le_iff₀ hp₀).2 hle) (not_le.2 (hb₂.trans_le (min_le_left ..)))
  refine ⟨?_, hm ▸ le_min hup (hup.trans ?_)⟩
  · have h := hmono ⟨le_rfl, hP⟩ hp hp.1
    simp only [hξ₂] at h
    rw [le_div_iff₀ hp₀] at h
    linarith only [h]
  · have := mul_le_mul_of_nonneg_left hm₁.le hp₀.le
    linarith only [this]

end QuenchedIntermittency
