module

public import QuenchedIntermittency.Ext.UpdB.Extended.Root
public import QuenchedIntermittency.Ext.UpdB.OrderSecond.Truncated
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Ext.UpdB.OrderSecond.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderSecond.GrowthMoment
import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelBounds
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import QuenchedIntermittency.Ext.UpdB.OrderSecond.TruncatedFirst

/-!
# The second moment of the truncated average

`sections/12-order.tex`, Step 8.3, the second moment: the class sum with the weights `𝖶_Q`. On the support of
the weights the oscillations of the windows of the level `k` are at most `2 T_k`, so half of the power of the
oscillation is bounded by a constant. The growth of the smoothed roots and the lower scale inequality enter as
numbers.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The weights `𝖶_Q` are a.e. measurable. -/
theorem order_aemeasurable_truncationWeight (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ : Vec d) (N : ℤ), 2 ≤ N → 4 * ((jd + 10 : ℕ) : ℤ) ≤ N → ∀ (M₀ a : ℝ) (y : cellIndex d (-N) (-2)),
        AEMeasurable (fun ω ↦ orderTruncationWeight (jd + 10) M₀ a N ξ
          (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) (inviscidSolution 0 ξ ω) y.1) M.P.toMeasure := by
  obtain ⟨γ₁, hγ₁, HA⟩ := order_aemeasurable_cellMoment d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HO⟩ := order_aemeasurable_oscillation d hd cstar hcstar.1
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot ξ N hN hNL M₀ a y ↦ ?_⟩
  have hbm : AEMeasurable (fun ω ↦ vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ))
      M.P.toMeasure := by
    have h := (HA γ hγ (hle.trans (min_le_left ..)) M hM hrot ξ 1 zero_le_one N hN y).ennreal_toReal
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.rpow_one]
    exact ENNReal.toReal_ofReal (vecNorm_nonneg _)
  refine (continuous_orderCutoff.measurable.comp_aemeasurable (hbm.div_const _)).mul
    (Finset.aemeasurable_fun_prod _ fun k hk ↦ ?_)
  obtain ⟨h₁, h₂⟩ := orderLevels_scale_mem (by omega) hNL (Finset.mem_range.1 hk)
  exact continuous_orderCutoff.measurable.comp_aemeasurable
    ((HO γ hγ (hle.trans (min_le_right ..)) M hM hrot ξ _ _ (orderWindow_subset (by omega) h₂ y)).div_const _)

/-- **The second moment of the truncated average.** Let `N ≥ 4 L₀`, `L₀ = j_d + 10`, and `v = p / r₀`. Suppose
`F_v(s) ≤ K 3 ^ (β s)`, `𝒮⁰_p(N - s) ≤ D 3 ^ (-η s) 𝒮⁰_p(N)`, `1 ≤ E 3 ^ ((d - a p) N) 𝒮⁰_p(N)` and
`-d + a p + β p - 2 η ≤ -θ < 0`. Then the second moment is at most
`P (2 M₀) ^ p (C ^ p (C K) ^ p D ² + d ^ (p / 2) E) 𝒮⁰_p(N) ²`, where `P` depends on `θ` and the data. -/
theorem order_truncated_sq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ θ : ℝ, 0 < θ → ∃ P : ℝ, 1 ≤ P ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
      p / (1 - 2 / (R : ℝ)) ≤ 2 * Λ * γ ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ K β D η E a M₀ : ℝ, 0 ≤ K → 0 ≤ D → 0 ≤ E → 0 < M₀ →
      -(d : ℝ) + a * p + β * p - 2 * η ≤ -θ →
      (∀ s : ℕ, orderF M e (p / (1 - 2 / (R : ℝ))) s ≤ K * (3 : ℝ) ^ (β * s)) →
      ∀ (N : ℤ) (hN : 2 ≤ N), 4 * ((jd + 10 : ℕ) : ℤ) ≤ N →
      (∀ s : ℕ, (s : ℤ) + 2 ≤ N → exexistSeq M e p (N - s).toNat ≤
        ENNReal.ofReal (D * (3 : ℝ) ^ (-η * s)) * inviscidStructureFn M e p N hN) →
      1 ≤ ENNReal.ofReal (E * (3 : ℝ) ^ ((d - a * p) * N)) * inviscidStructureFn M e p N hN →
      ∫⁻ ω, ENNReal.ofReal (inviscidTruncatedAvg (jd + 10) M₀ a p N ξ ω) ^ 2 ∂M.P.toMeasure ≤
        ENNReal.ofReal (P * (2 * M₀) ^ p * (C ^ p * (C * K) ^ p * D ^ 2 + (d : ℝ) ^ (p / 2) * E)) *
          inviscidStructureFn M e p N hN ^ 2 := by
  obtain ⟨C, hC, γ₁, hγ₁, HW⟩ := order_secondMoment_of_growth d hd cstar hcstar hjd hR Λ
    (show 0 < 2 * Λ by positivity)
  obtain ⟨γ₂, hγ₂, HM⟩ := order_mean_cellMoment d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HA⟩ := order_aemeasurable_cellMoment d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HWm⟩ := order_aemeasurable_truncationWeight d hd cstar hcstar jd
  refine ⟨C, hC, min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, fun θ hθ ↦ ?_⟩
  obtain ⟨P, hP, HW⟩ := HW θ hθ
  refine ⟨P, hP, ?_⟩
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  intro γ hγ hle p hp hpv M hM hrot e ξ he hξ K β D η E a M₀ hK hD hE hM₀ hexp hF N hN hNL hS hT
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  obtain ⟨hr₀, hr₁⟩ := order_holder_index_bounds hR
  have hp₀ : 0 < p := by linarith only [hp.1]
  have h2p : 2 * (p / 2) = p := mul_div_cancel₀ p two_ne_zero
  have inst (n l : ℤ) : Fintype (cellIndex d n l) := (finite_cellIndex d n l).fintype
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ≥0∞, S = inviscidStructureFn M e p N hN := ⟨_, rfl⟩
  rw [← hSdef] at hS hT ⊢
  let b (y : cellIndex d (-N) (-2)) (ω : ℤ → ShellField d) : ℝ :=
    vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ)
  have hb (y ω) : 0 ≤ b y ω := vecNorm_nonneg _
  let W (y : cellIndex d (-N) (-2)) (ω : ℤ → ShellField d) : ℝ :=
    orderTruncationWeight (jd + 10) M₀ a N ξ (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω)
      (inviscidSolution 0 ξ ω) y.1
  have hW₀ (y ω) : 0 ≤ W y ω := orderTruncationWeight_nonneg ..
  let T (s : ℝ) : ℝ := orderTruncationLevel M₀ a s
  have hT₀ (s : ℝ) : 0 < T s := orderTruncationLevel_pos hM₀ ..
  have h2T (s : ℝ) : (2 * T s) ^ p = (2 * M₀) ^ p * (3 : ℝ) ^ (a * p * s) := by
    rw [Real.mul_rpow zero_le_two (hT₀ s).le, orderTruncationLevel_rpow hM₀.le, ← mul_assoc,
      ← Real.mul_rpow zero_le_two hM₀.le]
  have hWm (y : cellIndex d (-N) (-2)) : AEMeasurable (W y) M.P.toMeasure :=
    HWm γ hγ hle₄ M hM hrot ξ N hN hNL M₀ a y
  -- the terminal class
  have hFsq (y : cellIndex d (-N) (-2)) (ω : ℤ → ShellField d) : ENNReal.ofReal (W y ω * b y ω ^ p) ^ 2 ≤
      ENNReal.ofReal ((2 * T N) ^ p) * ENNReal.ofReal (b y ω ^ p) := by
    have hbp : 0 ≤ b y ω ^ p := Real.rpow_nonneg (hb y ω) p
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by have := hT₀ N; positivity) p), pow_two,
      ← ENNReal.ofReal_mul (mul_nonneg (hW₀ y ω) hbp)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (mul_nonneg (hW₀ y ω) hbp)
      (Real.rpow_nonneg (by have := hT₀ N; positivity) p))
    · have h := orderCutoff_mul_rpow_le (hT₀ N) le_rfl hp₀.le (hb y ω)
      rw [sub_zero, Real.rpow_zero, mul_one] at h
      exact (mul_le_mul_of_nonneg_right (orderTruncationWeight_le_terminal ..) hbp).trans h
    · exact mul_le_of_le_one_left hbp (orderTruncationWeight_le_one ..)
  have H := HW γ hγ hle₁ p hp (p / 2) ⟨le_rfl, by linarith only [hp₀]⟩
    (h2p.symm ▸ ⟨hp.1.trans (le_div_self hp₀.le hr₀ hr₁), hpv⟩) M hM hrot e ξ he hξ K β (2 * η - a * p)
    ((2 * M₀) ^ p * D ^ 2) hK (by positivity) (by rw [h2p]; linarith only [hexp]) (by rwa [h2p]) N hNL
    (fun y ω ↦ ENNReal.ofReal (W y ω * b y ω ^ p))
    (fun y ↦ by
      simp only [ENNReal.ofReal_mul (hW₀ y _)]
      exact (hWm y).ennreal_ofReal.mul (HA γ hγ hle₃ M hM hrot ξ p hp₀.le N hN y))
    (fun k x ↦ orderCutoff (x / T ((k + 1) * (jd + 10) : ℕ))) (fun k ↦ (2 * T ((k + 1) * (jd + 10) : ℕ)) ^ (p / 2))
    (fun _ ↦ continuous_orderCutoff.comp (continuous_id.div_const _))
    (fun k ↦ Real.rpow_nonneg (by have := hT₀ ((k + 1) * (jd + 10) : ℕ); positivity) _)
    (fun k x hx ↦ by
      have h := orderCutoff_mul_rpow_le (hT₀ ((k + 1) * (jd + 10) : ℕ)) (show 0 ≤ p / 2 by positivity)
        (show p / 2 ≤ p by linarith only [hp₀]) hx
      rwa [sub_half] at h)
    (fun k hk h₁ h₂ y ω ↦ by
      rw [← ENNReal.ofReal_mul (orderCutoff_nonneg _), ← orderWindowOscillation_eq h₁ h₂]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (orderTruncationWeight_le_level _ _ _ _ _ _ _ _ hk)
        (Real.rpow_nonneg (hb y ω) p)))
    (S ^ 2) (fun k hk s hs ↦ by
      have h0 : 0 ≤ 2 * T s := by have := hT₀ s; positivity
      rw [← hs, ← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_mul_natCast h0, Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero, h2T]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (hS s (hs ▸ (orderLevels_scale_mem (by omega) hNL hk).2)) 2)).trans_eq ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow,
        ← Real.rpow_mul_natCast (by norm_num)]
      have h3 : (3 : ℝ) ^ (a * p * s) * (3 : ℝ) ^ (-η * s * (2 : ℕ)) = (3 : ℝ) ^ (-(2 * η - a * p) * s) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      rw [← h3]
      congr 2
      ring)
    (ENNReal.ofReal ((2 * T N) ^ p) * (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * S)) (by
      refine le_trans ?_ (mul_le_mul' le_rfl (hSdef ▸ HM γ hγ hle₂ M hM hrot e ξ he hξ p hp.1 N hN))
      rw [mul_left_comm, Finset.mul_sum (a := ENNReal.ofReal _)]
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono (hFsq y))
  simp only [order_truncatedAvg_eq hNL]
  refine H.trans ?_
  have hterm : ENNReal.ofReal (P * (3 : ℝ) ^ (-(d : ℝ) * N)) *
      (ENNReal.ofReal ((2 * T N) ^ p) * (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * S)) ≤
        ENNReal.ofReal (P * (2 * M₀) ^ p * ((d : ℝ) ^ (p / 2) * E)) * S ^ 2 := by
    have hexp' : (3 : ℝ) ^ (-(d : ℝ) * N) * (3 : ℝ) ^ (a * p * N) * (3 : ℝ) ^ ((d - a * p) * N) = 1 := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        show -(d : ℝ) * N + a * p * N + (d - a * p) * N = 0 by ring, Real.rpow_zero]
    rw [h2T, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine (le_mul_of_one_le_right' hT).trans_eq ?_
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity), ← pow_two]
    congr 2
    linear_combination P * (2 * M₀) ^ p * (d : ℝ) ^ (p / 2) * E * hexp'
  refine (add_le_add hterm le_rfl).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), h2p]
  congr 2
  ring

end QuenchedIntermittency
