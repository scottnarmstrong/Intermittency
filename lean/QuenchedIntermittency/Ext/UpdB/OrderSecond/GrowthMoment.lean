module

public import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelBounds
public import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelMoment
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# The second moment from a growth rate

`sections/12-order.tex`, Steps 8.2 and 8.3: the class sum of `order_secondMoment_of_levels` with the
oscillations bounded by a growth rate `β` of the smoothed roots, and the sum over the levels. The exponent of
the level `s` is `-d + 2 β t - η`, where `η` is the rate of the weights and of the structure function. Case
(a) has the weight `1`, `t = p` and `η = 0`; case (b) has the truncations and `t = p / 2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The index `r₀ = 1 - 2 / R` lies in `(0, 1]`. -/
theorem order_holder_index_bounds {R : ℕ} (hR : 10 ≤ R) : 0 < 1 - 2 / (R : ℝ) ∧ 1 - 2 / (R : ℝ) ≤ 1 := by
  have h : (10 : ℝ) ≤ R := by exact_mod_cast hR
  exact ⟨sub_pos.2 ((div_lt_one (by linarith only [h])).2 (by linarith only [h])), sub_le_self _ (by positivity)⟩

/-- The scales `s = (k + 1) L₀` of the levels lie in `[L₀, N - 2]`. -/
theorem orderLevels_scale_mem {L₀ : ℕ} (hL : 2 ≤ L₀) {N : ℤ} (hN : 4 * (L₀ : ℤ) ≤ N) {k : ℕ}
    (hk : k < orderLevels L₀ N) : L₀ ≤ (k + 1) * L₀ ∧ (((k + 1) * L₀ : ℕ) : ℤ) + 2 ≤ N := by
  have h := (orderLevels_bounds hL hN).2.1 k hk
  unfold orderLevelScale at h
  refine ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos k), ?_⟩
  push_cast at h ⊢
  linarith only [h]

/-- **The second moment from a growth rate.** Let `v = 2 t / r₀`, `F_v(s) ≤ K 3 ^ (β s)` and
`κ_k ² 𝒮⁰_p(N - s) ² ≤ D 3 ^ (-η s) S` for `s = (k + 1) L₀`, with `-d + 2 β t - η ≤ -θ < 0`. Then the second
moment of the weighted average is at most `P 3 ^ (-d N) T + P C ^ p (C K) ^ (2 t) D S`, where `T` bounds the
mean of the second moments of the cells. -/
theorem order_secondMoment_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ θ : ℝ, 0 < θ → ∃ P : ℝ, 1 ≤ P ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ t ∈ Set.Icc (p / 2) (5 / 4 * p),
    2 * t / (1 - 2 / (R : ℝ)) ∈ Set.Icc (2 : ℝ) (Q * γ ^ (-(1 / 2 : ℝ))) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ K β η D : ℝ, 0 ≤ K → 0 ≤ D →
    -(d : ℝ) + β * (2 * t) - η ≤ -θ →
    (∀ s : ℕ, orderF M e (2 * t / (1 - 2 / (R : ℝ))) s ≤ K * (3 : ℝ) ^ (β * s)) →
    ∀ N : ℤ, 4 * ((jd + 10 : ℕ) : ℤ) ≤ N → ∀ [∀ n l : ℤ, Fintype (cellIndex d n l)]
      (F : cellIndex d (-N) (-2) → (ℤ → ShellField d) → ℝ≥0∞), (∀ y, AEMeasurable (F y) M.P.toMeasure) →
    ∀ (g : ℕ → ℝ → ℝ) (κ : ℕ → ℝ), (∀ k, Continuous (g k)) → (∀ k, 0 ≤ κ k) →
      (∀ k x, 0 ≤ x → g k x * x ^ p ≤ κ k * x ^ t) →
      (∀ k < orderLevels (jd + 10) N, ∀ (h₁ : -N ≤ -(((k + 1) * (jd + 10) : ℕ) : ℤ) - 2)
        (h₂ : -(((k + 1) * (jd + 10) : ℕ) : ℤ) - 2 ≤ -2) y ω,
        F y ω ≤ ENNReal.ofReal (g k (cubeOscillation (cube (latticePt (-(((k + 1) * (jd + 10) : ℕ) : ℤ) - 2)
          ((crvar2Equiv h₁ h₂).symm y).1.1) (-(((k + 1) * (jd + 10) : ℕ) : ℤ)))
          (-(((k + 1) * (jd + 10) : ℕ) : ℤ)) (inviscidSolution 0 ξ ω))) *
        ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p)) →
    ∀ S : ℝ≥0∞, (∀ k < orderLevels (jd + 10) N, ∀ s : ℕ, s = (k + 1) * (jd + 10) →
      ENNReal.ofReal (κ k) ^ 2 * exexistSeq M e p (N - s).toNat ^ 2 ≤
        ENNReal.ofReal (D * (3 : ℝ) ^ (-η * s)) * S) →
    ∀ T : ℝ≥0∞, (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
        ∑ y, ∫⁻ ω, F y ω ^ 2 ∂M.P.toMeasure ≤ T →
    ∫⁻ ω, ((Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ * ∑ y, F y ω) ^ 2 ∂M.P.toMeasure ≤
      ENNReal.ofReal (P * (3 : ℝ) ^ (-(d : ℝ) * N)) * T +
        ENNReal.ofReal (P * (C ^ p * (C * K) ^ (2 * t) * D)) * S := by
  obtain ⟨CW, hCW, γ₁, hγ₁, HW⟩ := order_secondMoment_of_levels d hd hcstar hjd hR Λ
  obtain ⟨CO, hCO, γ₂, hγ₂, HO⟩ := order_level_oscillation d hd cstar hcstar jd hQ
  have hCW₀ : 0 < CW := zero_lt_one.trans_le hCW
  have hCO₀ : 0 < CO := zero_lt_one.trans_le hCO
  refine ⟨max CW CO, hCW.trans (le_max_left ..), min γ₁ γ₂, lt_min hγ₁.1 hγ₂, fun θ hθ ↦ ?_⟩
  obtain ⟨G, hG, HG⟩ := order_geometric_levels hθ
  obtain ⟨P₁, hP₁⟩ : ∃ P : ℝ, P = 2 * (3 : ℝ) ^ (d * (2 * (jd + 10))) * G := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P : ℝ, P = 2 * (3 : ℝ) ^ (d * (3 * (jd + 10))) * (3 : ℝ) ^ (2 * (d : ℝ)) := ⟨_, rfl⟩
  have hP₁₁ : 1 ≤ P₁ := hP₁ ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by norm_num))) hG
  refine ⟨max P₁ P₂, hP₁₁.trans (le_max_left ..), ?_⟩
  intro γ hγ hle p hp t ht hv M hM hrot e ξ he hξ K β η D hK hD hexp hF N hNL _ F hFm g κ hg hκ hgκ hFg S hS T hT
  obtain ⟨hr₀, -⟩ := order_holder_index_bounds hR
  have hp₀ : 0 < p := by linarith only [hp.1]
  have ht₀ : 0 ≤ t := by linarith only [ht.1, hp₀]
  refine (HW γ ⟨hγ, hle.trans (min_le_left ..)⟩ p hp t ht M hM hrot e he ξ hξ N hNL F hFm g κ hg hκ hgκ hFg
    (fun k ↦ ENNReal.ofReal ((CO * K) ^ (2 * t / (1 - 2 / (R : ℝ))) *
      (3 : ℝ) ^ (β * (2 * t / (1 - 2 / (R : ℝ))) * ((k + 1) * (jd + 10) : ℕ))))
    (fun k _ s hs z hz ↦ hs ▸ HO γ hγ (hle.trans (min_le_right ..)) _ hv M hM hrot e ξ he hξ K β hK s
      (hs ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) (hF s) z hz) T hT).trans (add_le_add ?_ ?_)
  · rw [order_classFactor]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hcast : ((d * (N - 2).toNat : ℕ) : ℝ) = d * (N - 2) := by
      have h : (((N - 2).toNat : ℤ) : ℝ) = ((N - 2 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at h ⊢
      rw [h]
    rw [hcast, show -((d : ℝ) * (N - 2)) = 2 * d + -(d : ℝ) * N by ring, Real.rpow_add (by norm_num), ← mul_assoc,
      ← hP₂]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  refine (HG (jd + 10) (by omega) (2 * (3 : ℝ) ^ (d * (2 * (jd + 10))) *
    (max CW CO ^ p * (max CW CO * K) ^ (2 * t) * D)) (by positivity) _ _ S fun k hk ↦ ?_).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, s = (k + 1) * (jd + 10) := ⟨_, rfl⟩
    have hSk := hS k hk s hs
    simp only [← hs]
    rw [order_level_rpow (by positivity) hr₀.le, div_mul_cancel₀ _ hr₀.ne', order_classFactor,
      mul_left_comm (ENNReal.ofReal (κ k) ^ 2)]
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hSk) le_rfl) le_rfl).trans ?_
    rw [← mul_assoc, mul_right_comm _ S, mul_right_comm _ S, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hexp' : (3 : ℝ) ^ (-η * s) * (3 : ℝ) ^ (-((d * s : ℕ) : ℝ)) * (3 : ℝ) ^ (β * (2 * t) * s) ≤
        (3 : ℝ) ^ (-θ * (s : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h := mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg (α := ℝ) s)
      push_cast
      linarith only [h]
    have hc₁ : CW ^ p ≤ max CW CO ^ p := Real.rpow_le_rpow hCW₀.le (le_max_left ..) hp₀.le
    have hc₂ : (CO * K) ^ (2 * t) ≤ (max CW CO * K) ^ (2 * t) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (le_max_right ..) hK) (by positivity)
    calc _ = 2 * (3 : ℝ) ^ (d * (2 * (jd + 10))) * (CW ^ p * (CO * K) ^ (2 * t) * D) *
          ((3 : ℝ) ^ (-η * s) * (3 : ℝ) ^ (-((d * s : ℕ) : ℝ)) * (3 : ℝ) ^ (β * (2 * t) * s)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul hc₁ hc₂ (by positivity) (by positivity)) hD) (by positivity)) hexp'
          (by positivity) (by positivity)
  · have h := mul_le_mul_of_nonneg_right (le_max_left P₁ P₂)
      (show 0 ≤ max CW CO ^ p * (max CW CO * K) ^ (2 * t) * D by positivity)
    refine le_trans (le_of_eq ?_) h
    rw [hP₁]
    ring

end QuenchedIntermittency
