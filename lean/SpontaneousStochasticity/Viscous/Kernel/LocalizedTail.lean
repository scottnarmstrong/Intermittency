module

public import SpontaneousStochasticity.Viscous.Data.Localized
import SpontaneousStochasticity.Viscous.Kernel.TailMajorant

/-! # Localized tail for radii controlling the distance of the start to zero -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter Homogenization Topology MarkovProcess.Semigroup
open Algsuperdiff.Section5.Field (streamLogWeight)
open DivergenceFormProcess.Decay DivergenceFormProcess.Form

noncomputable section

private theorem log_weight_le_sqrt {s H t : ℝ} (hs : 1 ≤ s) (hH : 1 ≤ H)
    (ht : 0 < t) (hts : t ≤ H * s) :
    streamLogWeight t ≤ (1 + 2 * Real.sqrt H) * Real.sqrt s := by
  have hsqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hlog := Real.log_le_rpow_div ht.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hlog
  have hsqrt' := Real.sqrt_le_sqrt hts
  rw [Real.sqrt_mul (zero_le_one.trans hH)] at hsqrt'
  unfold streamLogWeight
  linarith only [hlog, hsqrt, hsqrt']

private theorem clipped_ratio_le {t r s H c p σ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hc : 0 < c) (hp : 0 ≤ p) (hσ : 0 < σ)
    (hts : t ≤ H * s) (hrs : r ≤ s / σ) :
    r / (2 * min ((c / t) ^ p) (r / 2)) ≤
      max 1 ((H / c) ^ p / (2 * σ)) * s ^ (p + 1) := by
  have hspos := zero_lt_one.trans_le hs
  have hfreeze : 0 < (c / t) ^ p := Real.rpow_pos_of_pos (div_pos hc ht) _
  have hsPow : 1 ≤ s ^ (p + 1) := Real.one_le_rpow hs (by positivity)
  rcases min_choice ((c / t) ^ p) (r / 2) with h | h
  · rw [h]
    have hpow : (t / c) ^ p ≤ (H / c) ^ p * s ^ p := by
      rw [← Real.mul_rpow (by positivity) hspos.le]
      apply Real.rpow_le_rpow (by positivity) _ hp
      calc
        t / c ≤ (H * s) / c := div_le_div_of_nonneg_right hts hc.le
        _ = (H / c) * s := by ring
    have hrecip : ((c / t) ^ p)⁻¹ = (t / c) ^ p := by
      rw [← Real.inv_rpow (by positivity : 0 ≤ c / t), inv_div]
    calc
      r / (2 * (c / t) ^ p) = (r / 2) * (t / c) ^ p := by
        rw [← hrecip]
        ring
      _ ≤ ((s / σ) / 2) * ((H / c) ^ p * s ^ p) := by gcongr
      _ = ((H / c) ^ p / (2 * σ)) * s ^ (p + 1) := by
        rw [Real.rpow_add hspos, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hspos.le _)
  · rw [h, show 2 * (r / 2) = r by ring, div_self hr.ne']
    exact hsPow.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

/-- The localized tail admits a single decaying majorant in `sqrt μ * r`
when the shift is bounded below and the observation radius dominates the
distance of the start to the origin. -/
theorem exists_viscous_localized_tail_majorant {d : ℕ} [NeZero d]
    {A : WholeSpaceAnalyticData d} (L : WholeSpaceLocalizedSplitData A)
    {C c p μmin K : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 ≤ p)
    (hμmin : 0 < μmin) (hK : 0 < K)
    (hfreeze : ∀ x, L.freezingRadius x = (c / (1 + euclideanNorm x)) ^ p)
    (hrough : ∀ x r, L.roughBound x r = C * streamLogWeight (1 + euclideanNorm x + r))
    (hsmooth : ∀ x r, L.smoothDivBound x r = C * streamLogWeight (1 + euclideanNorm x + r)) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ (μ : PositiveShift) (x : Vec d) {r : ℝ}, 0 < r → μmin ≤ (μ : ℝ) →
        1 + euclideanNorm x ≤ K * r → 1 ≤ Real.sqrt (μ : ℝ) * r →
        L.tail μ x r ≤ b (Real.sqrt (μ : ℝ) * r) := by
  let σ := Real.sqrt μmin
  let H := max 1 ((K + 1) / σ)
  let W := C * (1 + 2 * Real.sqrt H)
  let U := Real.sqrt 2 * (A.nu + W + 2 * W * Real.sqrt (A.nu / μmin))
  let B := max 1 ((H / c) ^ p / (2 * σ))
  have hσ : 0 < σ := Real.sqrt_pos.2 hμmin
  have hH : 1 ≤ H := le_max_left _ _
  have hν := A.hnu
  have hU : 0 < U := by dsimp only [U, W]; positivity
  have hα : 0 < L.holderExponent :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le L.holderExponent_mem.1
  obtain ⟨b, hb, hmajor⟩ := exists_viscous_frozen_tail_majorant A.hd hν hα hU
    (show 1 ≤ B from le_max_left _ _) (show 0 ≤ p + 1 by positivity)
  refine ⟨b, hb, ?_⟩
  intro μ x r hr hμ hxr hs
  let s := Real.sqrt (μ : ℝ) * r
  let s₀ := Real.sqrt (μ : ℝ) * L.clippedFreezingRadius x r
  let Λ := localizedAgmonUpper A.nu (μ : ℝ) (L.roughBound x r) (L.smoothDivBound x r)
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hμsqrt : 0 < Real.sqrt (μ : ℝ) := Real.sqrt_pos.2 μ.property
  have hs₀ : 0 < s₀ := mul_pos hμsqrt (L.clippedFreezingRadius_pos x hr)
  have hclip : s₀ ≤ s / 2 := by
    dsimp only [s, s₀]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (L.clippedFreezingRadius_le_half x r) hμsqrt.le
  have hΛ : 0 < Λ := localizedAgmonUpper_pos hν
    (L.roughBound_nonneg x r hr.le) (L.smoothDivBound_nonneg x r hr.le)
  let t := 1 + euclideanNorm x
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (euclideanNorm_nonneg x)
  have hrs : r ≤ s / σ := (le_div_iff₀ hσ).2
    (by simpa only [s, mul_comm] using mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hμ) hr.le)
  have hts : t + r ≤ H * s := by
    calc
      t + r ≤ (K + 1) * r := by linarith only [hxr]
      _ ≤ (K + 1) * (s / σ) := mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = ((K + 1) / σ) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hspos.le
  have hlog := log_weight_le_sqrt hs hH (add_pos ht hr) hts
  have hbound : C * streamLogWeight (t + r) ≤ W * Real.sqrt s := by
    dsimp only [W]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog hC.le
  have hKs : L.roughBound x r ≤ W * Real.sqrt s := (hrough x r).trans_le hbound
  have hKl : L.smoothDivBound x r ≤ W * Real.sqrt s := (hsmooth x r).trans_le hbound
  have hΛU : Λ ≤ U * Real.sqrt s := by
    have hmass := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hν.le hμmin hμ)
    have h1 : 1 ≤ Real.sqrt s := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ s from hs)
    have hνs : A.nu ≤ A.nu * Real.sqrt s := le_mul_of_one_le_right hν.le h1
    have hKl0 := L.smoothDivBound_nonneg x r hr.le
    have hprod : 2 * L.smoothDivBound x r * Real.sqrt (A.nu / (μ : ℝ)) ≤
        2 * (W * Real.sqrt s) * Real.sqrt (A.nu / μmin) := by
      gcongr
    have hsum := add_le_add (add_le_add hνs hKs) hprod
    dsimp only [Λ, U, localizedAgmonUpper]
    convert mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2) using 1
    ring
  have hratio : s / (2 * s₀) ≤ B * s ^ (p + 1) := by
    have heq : s / (2 * s₀) = r / (2 * L.clippedFreezingRadius x r) := by
      dsimp only [s, s₀]
      field_simp [hμsqrt.ne', (L.clippedFreezingRadius_pos x hr).ne']
    rw [heq, WholeSpaceLocalizedSplitData.clippedFreezingRadius, hfreeze]
    exact clipped_ratio_le ht hr hs hH hc hp hσ ((le_add_of_nonneg_right hr.le).trans hts) hrs
  exact hmajor hs hs₀ hclip hΛ hΛU hratio

end

end SpontaneousStochasticity.Viscous
