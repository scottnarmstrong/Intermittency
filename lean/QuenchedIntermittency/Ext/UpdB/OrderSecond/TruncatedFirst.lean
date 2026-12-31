module

public import QuenchedIntermittency.Ext.UpdB.Extended.Root
public import QuenchedIntermittency.Ext.UpdB.OrderSecond.Truncated
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Ext.UpdB.OrderSecond.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderSecond.GrowthMoment
import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelBounds
import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelMoment
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit

/-!
# The discarded parts of the truncated average

`sections/12-order.tex`, Step 8.3, the first moment: the part of the spatial average discarded by the weights
`𝖶_Q` is at most a sum over the levels and a terminal term. The growth of the smoothed roots, the lower scale
inequality and the bound of the structure function at the order `t = p + ϑ` enter as numbers.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The powers of a truncation level. -/
theorem orderTruncationLevel_rpow {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (a s x : ℝ) :
    orderTruncationLevel M₀ a s ^ x = M₀ ^ x * (3 : ℝ) ^ (a * x * s) := by
  unfold orderTruncationLevel
  rw [Real.mul_rpow hM₀ (by positivity), ← Real.rpow_mul (by norm_num)]
  congr 2
  ring

/-- **The discarded parts.** Let `N ≥ 4 L₀`, `L₀ = j_d + 10`, `p ≤ t ≤ 5 p / 4` and `v = t / r₀`. Suppose
`F_v(s) ≤ K 3 ^ (β s)`, `𝒮⁰_p(N - s) ≤ D 3 ^ (-η s) 𝒮⁰_p(N)`, `𝒮⁰_t(N) ≤ E 3 ^ (a (t - p) N) 𝒮⁰_p(N)` and
`β t - a (t - p) - η ≤ -θ < 0`. Then the discarded parts have the mean at most
`M₀ ^ (-(t - p)) (G C ^ p (C K) ^ t D + d ^ (t / 2) E) 𝒮⁰_p(N)`. -/
theorem order_truncated_discarded_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ θ : ℝ, 0 < θ → ∃ G : ℝ, 1 ≤ G ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ t ∈ Set.Icc p (5 / 4 * p),
      t / (1 - 2 / (R : ℝ)) ≤ 2 * Λ * γ ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ K β D η E a M₀ : ℝ, 0 ≤ K → 0 ≤ D → 0 ≤ E → 0 < M₀ →
      β * t - a * (t - p) - η ≤ -θ →
      (∀ s : ℕ, orderF M e (t / (1 - 2 / (R : ℝ))) s ≤ K * (3 : ℝ) ^ (β * s)) →
      ∀ (N : ℤ) (hN : 2 ≤ N), 4 * ((jd + 10 : ℕ) : ℤ) ≤ N →
      (∀ s : ℕ, (s : ℤ) + 2 ≤ N → exexistSeq M e p (N - s).toNat ≤
        ENNReal.ofReal (D * (3 : ℝ) ^ (-η * s)) * inviscidStructureFn M e p N hN) →
      inviscidStructureFn M e t N hN ≤
        ENNReal.ofReal (E * (3 : ℝ) ^ (a * (t - p) * N)) * inviscidStructureFn M e p N hN →
      ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ∂M.P.toMeasure ≤
        ∫⁻ ω, ENNReal.ofReal (inviscidTruncatedAvg (jd + 10) M₀ a p N ξ ω) ∂M.P.toMeasure +
          ENNReal.ofReal (M₀ ^ (-(t - p)) * (G * C ^ p * (C * K) ^ t * D + (d : ℝ) ^ (t / 2) * E)) *
            inviscidStructureFn M e p N hN := by
  obtain ⟨CW, hCW, γ₁, hγ₁, HW⟩ := order_level_moment d hd hcstar hjd hR Λ
  obtain ⟨CO, hCO, γ₂, hγ₂, HO⟩ := order_level_oscillation d hd cstar hcstar jd (show 0 < 2 * Λ by positivity)
  obtain ⟨γ₃, hγ₃, HM⟩ := order_mean_cellMoment d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HA⟩ := order_aemeasurable_cellMoment d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HOm⟩ := order_aemeasurable_oscillation d hd cstar hcstar.1
  have hCW₀ : 0 < CW := zero_lt_one.trans_le hCW
  have hCO₀ : 0 < CO := zero_lt_one.trans_le hCO
  refine ⟨max CW CO, hCW.trans (le_max_left ..), min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)),
    by have := hγ₁.1; positivity, fun θ hθ ↦ ?_⟩
  obtain ⟨G, hG, HG⟩ := order_geometric_levels hθ
  refine ⟨G, hG, ?_⟩
  intro γ hγ hle p hp t ht htv M hM hrot e ξ he hξ K β D η E a M₀ hK hD hE hM₀ hexp hF N hN hNL hS hT
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  obtain ⟨hr₀, hr₁⟩ := order_holder_index_bounds hR
  obtain ⟨r₀, hr⟩ : ∃ r₀ : ℝ, r₀ = 1 - 2 / (R : ℝ) := ⟨_, rfl⟩
  rw [← hr] at hr₀ hr₁ htv hF
  have hp₀ : 0 < p := by linarith only [hp.1]
  have ht₀ : 0 < t := hp₀.trans_le ht.1
  have hϑ : 0 ≤ t - p := sub_nonneg.2 ht.1
  have hvI : t / r₀ ∈ Set.Icc (2 : ℝ) (2 * Λ * γ ^ (-(1 / 2 : ℝ))) :=
    ⟨(hp.1.trans ht.1).trans (le_div_self ht₀.le hr₀ hr₁), htv⟩
  have inst (n l : ℤ) : Fintype (cellIndex d n l) := (finite_cellIndex d n l).fintype
  have hcard : (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ ≠ ∞ := by
    have : Nonempty (cellIndex d (-N) (-2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
    exact ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ≥0∞, S = inviscidStructureFn M e p N hN := ⟨_, rfl⟩
  rw [← hSdef] at hS hT ⊢
  have hlev {k : ℕ} (hk : k < orderLevels (jd + 10) N) := orderLevels_scale_mem (by omega) hNL hk
  let b (y : cellIndex d (-N) (-2)) (ω : ℤ → ShellField d) : ℝ :=
    vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ)
  have hb (y ω) : 0 ≤ b y ω := vecNorm_nonneg _
  let T : ℝ := orderTruncationLevel M₀ a N
  have hT₀ : 0 < T := orderTruncationLevel_pos hM₀ ..
  -- the discarded parts of the levels and of the cells
  let X (k : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ := (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
    ∑ y : cellIndex d (-N) (-2), ENNReal.ofReal (1 - orderCutoff
      (orderWindowOscillation N ((k + 1) * (jd + 10)) (inviscidSolution 0 ξ ω) y.1 /
        orderTruncationLevel M₀ a ((k + 1) * (jd + 10) : ℕ))) * ENNReal.ofReal (b y ω ^ p)
  let Y (ω : ℤ → ShellField d) : ℝ≥0∞ := (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
    ∑ y : cellIndex d (-N) (-2), ENNReal.ofReal (T ^ (-(t - p))) * ENNReal.ofReal (b y ω ^ t)
  have hYm : AEMeasurable Y M.P.toMeasure := aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun y _ ↦
    aemeasurable_const.mul (HA γ hγ hle₄ M hM hrot ξ t ht₀.le N hN y))
  have hXm (k : ℕ) (hk : k ∈ Finset.range (orderLevels (jd + 10) N)) : AEMeasurable (X k) M.P.toMeasure := by
    obtain ⟨h₁, h₂⟩ := hlev (Finset.mem_range.1 hk)
    refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun y _ ↦ AEMeasurable.mul ?_
      (HA γ hγ hle₄ M hM hrot ξ p hp₀.le N hN y))
    exact ((continuous_const.sub (continuous_orderCutoff.comp (continuous_id.div_const _))).measurable.comp_aemeasurable
      (HOm γ hγ hle₅ M hM hrot ξ _ _ (orderWindow_subset (by omega) h₂ y))).ennreal_ofReal
  have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ≤
      ENNReal.ofReal (inviscidTruncatedAvg (jd + 10) M₀ a p N ξ ω) +
        (Y ω + ∑ k ∈ Finset.range (orderLevels (jd + 10) N), X k ω) := by
    have htr : ENNReal.ofReal (inviscidTruncatedAvg (jd + 10) M₀ a p N ξ ω) =
        (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ * ∑ y : cellIndex d (-N) (-2), ENNReal.ofReal
          (orderTruncationWeight (jd + 10) M₀ a N ξ (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω)
            (inviscidSolution 0 ξ ω) y.1 * b y ω ^ p) := order_truncatedAvg_eq hNL M₀ a p ξ ω
    rw [order_spatialAvg_eq, htr]
    simp only [X, Y]
    rw [← Finset.mul_sum (a := (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹), ← mul_add, ← mul_add, Finset.sum_comm,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ ?_)
    have hbp : 0 ≤ b y ω ^ p := Real.rpow_nonneg (hb y ω) p
    have h₀ (x : ℝ) : 0 ≤ 1 - orderCutoff x := sub_nonneg.2 (orderCutoff_le_one x)
    have h₁ := mul_le_mul_of_nonneg_right (one_le_orderTruncationWeight_add (jd + 10) M₀ a N ξ
      (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) (inviscidSolution 0 ξ ω) y.1) hbp
    have h₂ := one_sub_orderCutoff_mul_rpow_le (p := p) hT₀ hϑ (hb y ω)
    rw [add_sub_cancel] at h₂
    rw [one_mul, add_mul, add_mul] at h₁
    simp only [← ENNReal.ofReal_mul (h₀ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (h₀ _) hbp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hb y ω) t))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (h₀ _) hbp),
      ← ENNReal.ofReal_add (mul_nonneg (orderTruncationWeight_nonneg ..) hbp) (add_nonneg
        (mul_nonneg (by positivity) (Real.rpow_nonneg (hb y ω) t))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (h₀ _) hbp)), ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal (h₁.trans (add_le_add le_rfl (add_le_add h₂ le_rfl)))
  -- the terminal level
  have hYle : ∫⁻ ω, Y ω ∂M.P.toMeasure ≤ ENNReal.ofReal (M₀ ^ (-(t - p)) * ((d : ℝ) ^ (t / 2) * E)) * S := by
    have h₁ : ∫⁻ ω, Y ω ∂M.P.toMeasure ≤ ENNReal.ofReal (T ^ (-(t - p))) *
        (ENNReal.ofReal ((d : ℝ) ^ (t / 2)) * inviscidStructureFn M e t N hN) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl
        (HM γ hγ hle₃ M hM hrot e ξ he hξ t (hp.1.trans ht.1) N hN))
      simp only [Y]
      have hm (y : cellIndex d (-N) (-2)) : AEMeasurable (fun ω ↦ ENNReal.ofReal (T ^ (-(t - p))) *
          ENNReal.ofReal (b y ω ^ t)) M.P.toMeasure :=
        aemeasurable_const.mul (HA γ hγ hle₄ M hM hrot ξ t ht₀.le N hN y)
      rw [lintegral_const_mul' _ _ hcard, lintegral_finsetSum' _ fun y _ ↦ hm y,
        mul_left_comm (ENNReal.ofReal _), Finset.mul_sum (a := ENNReal.ofReal _)]
      exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    refine h₁.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hT)).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      orderTruncationLevel_rpow hM₀.le]
    have h₂ : (3 : ℝ) ^ (a * -(t - p) * N) * (3 : ℝ) ^ (a * (t - p) * N) = 1 := by
      rw [← Real.rpow_add (by norm_num), show a * -(t - p) * N + a * (t - p) * N = 0 by ring, Real.rpow_zero]
    congr 2
    linear_combination M₀ ^ (-(t - p)) * (d : ℝ) ^ (t / 2) * E * h₂
  -- the levels
  have hXle : ∑ k ∈ Finset.range (orderLevels (jd + 10) N), ∫⁻ ω, X k ω ∂M.P.toMeasure ≤
      ENNReal.ofReal (M₀ ^ (-(t - p)) * (max CW CO ^ p * (max CW CO * K) ^ t * D) * G) * S := by
    refine HG (jd + 10) (by omega) _ (by positivity) _ _ S fun k hk ↦ ?_
    obtain ⟨h₁, h₂⟩ := hlev hk
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = (k + 1) * (jd + 10) := ⟨_, rfl⟩
    simp only [X, ← hs] at h₁ h₂ ⊢
    have hTs : 0 < orderTruncationLevel M₀ a s := orderTruncationLevel_pos hM₀ ..
    have h := HW γ ⟨hγ, hle₁⟩ p hp t ⟨by linarith only [ht.1, hp₀], ht.2⟩ M hM hrot e he ξ hξ N s (N - s).toNat h₁
      (by omega) (by omega) (by omega) (by omega)
      (fun x ↦ 1 - orderCutoff (x / orderTruncationLevel M₀ a s)) (orderTruncationLevel M₀ a s ^ (-(t - p)))
      (continuous_const.sub (continuous_orderCutoff.comp (continuous_id.div_const _))) (by positivity)
      (fun x hx ↦ by
        have h := one_sub_orderCutoff_mul_rpow_le (p := p) hTs hϑ hx
        rwa [add_sub_cancel] at h) _ (fun z hz ↦ by
          have h := HO γ hγ hle₂ (t / r₀) hvI M hM hrot e ξ he hξ K β hK s h₁ (hF s) z hz
          rwa [← hr])
    rw [← hr, order_level_rpow (by positivity) hr₀.le, div_mul_cancel₀ _ hr₀.ne', orderTruncationLevel_rpow hM₀.le] at h
    simp only [orderWindowOscillation_eq (show -N ≤ -(s : ℤ) - 2 by omega) (show -(s : ℤ) - 2 ≤ -2 by omega)]
    refine h.trans ((mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hS s h₂))) le_rfl).trans ?_)
    rw [← mul_assoc (ENNReal.ofReal (CW ^ p)), ← mul_assoc (ENNReal.ofReal (M₀ ^ _ * _)), mul_right_comm _ S,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hexp' : (3 : ℝ) ^ (a * -(t - p) * s) * (3 : ℝ) ^ (-η * s) * (3 : ℝ) ^ (β * t * s) ≤
        (3 : ℝ) ^ (-θ * (s : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h := mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg (α := ℝ) s)
      linarith only [h]
    have hc₁ : CW ^ p ≤ max CW CO ^ p := Real.rpow_le_rpow hCW₀.le (le_max_left ..) hp₀.le
    have hc₂ : (CO * K) ^ t ≤ (max CW CO * K) ^ t :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (le_max_right ..) hK) ht₀.le
    calc _ = M₀ ^ (-(t - p)) * (CW ^ p * (CO * K) ^ t * D) *
          ((3 : ℝ) ^ (a * -(t - p) * s) * (3 : ℝ) ^ (-η * s) * (3 : ℝ) ^ (β * t * s)) := by ring
      _ ≤ _ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hc₁ hc₂ (by positivity) (by positivity)) hD) (by positivity)) hexp' (by positivity)
            (by positivity)
  refine (lintegral_mono hpt).trans ?_
  have hXs : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (orderLevels (jd + 10) N), X k ω) M.P.toMeasure :=
    Finset.aemeasurable_fun_sum _ hXm
  have hYX : AEMeasurable (fun ω ↦ Y ω + ∑ k ∈ Finset.range (orderLevels (jd + 10) N), X k ω) M.P.toMeasure :=
    hYm.add hXs
  rw [lintegral_add_right' _ hYX, lintegral_add_left' hYm,
    lintegral_finsetSum' _ hXm]
  refine add_le_add le_rfl ((add_le_add hYle hXle).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end QuenchedIntermittency
