module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
import AnomalousScaling.Frozen.Defs.growthExponent
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Frozen.dissipationMoment_exponent
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Frozen.exists_isEnergyMeasure
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Zero.Limits.Scale
import ScalarMultifractal.Dimension.Lower.Slopes

/-! # The dissipation exponents on `[1, p_*/2]` (Theorem 3.1(a))

Source: `sections/05-dimension.tex:33-39`. With the exponents `ξ_p` of *The intermittent field*, `μ_q = ξ_{2q} - γq`
is convex and nonnegative on `[1, p_*/2]` and vanishes at `1`; the last bound of *The intermittent field*'s Theorem
3.4(b) at `p = 2q` bounds `μ_q` for `1 < q ≤ 1 + h^{-1/2}/2`, hence the right derivative at `1`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency

namespace ScalarMultifractal.Dimension.Lower

variable {d : ℕ}

/-- The dissipation exponents are `μ_q = ξ_{2q} - γq` on `[1, p_*/2]`, with `ξ` the exponents of *The intermittent
field*'s Theorem 3.4(b); `μ_1 = 0`. The bounds of that theorem used here are repeated in the conclusion. -/
private theorem exists_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∃ ξ : ℝ → ℝ,
        (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (ξ (2 * q) - γ * q) ∧
          (∀ x : ℝ, IsDissipationExponent M q x → x = ξ (2 * q) - γ * q) ∧
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
              ((k : ℝ) + 2)) atTop (𝓝 (ξ (2 * q)))) ∧
        ξ 2 = γ ∧ ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧ (∀ p ∈ Set.Icc 2 pstar, p * γ / 2 ≤ ξ p) ∧
        ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
          ξ (2 + x) - γ * growthExponent d (2 + x) ≤ C * γ * x * h ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨γ₁, c₁, C, h₁, hc₁, hC, H₁⟩ := exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, _, h₂, hc₂, _, H₂⟩ := dissipationMoment_exponent d hd cstar hcstar κ hκ
  obtain ⟨γ₃, h₃, H₃⟩ := exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), min c₁ c₂, C, by positivity, by positivity, hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  intro h pstar
  obtain ⟨h4₁, _, H₁⟩ := H₁ γ hγ hle.1
  obtain ⟨h4₂, _, H₂⟩ := H₂ γ hγ hle.2.1
  have hr : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := pos_of_mul_pos_right (four_pos.trans_le h4₁) hc₁.le
  have hp₁ : pstar ≤ c₁ * (γ * h) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have hp₂ : pstar ≤ c₂ * (γ * h) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
  have h4 : 4 ≤ pstar := (le_min h4₁ h4₂).trans_eq (min_mul_of_nonneg _ _ hr.le).symm
  refine ⟨h4, fun M hM hrot ↦ ?_⟩
  obtain ⟨ξ, hξ, hconv, -, hbd, hlast⟩ := H₁ M hM hrot
  obtain ⟨μ₀, hμ₀⟩ := (H₃ γ hγ hle.2.2 M hM hrot).1 0
  obtain ⟨e, he⟩ := exexist_unit_vec d (by omega)
  -- the limit of `N⁻¹ log₃ 𝒟_q(N)` for an energy measure
  have hD (μ) (hμ : IsEnergyMeasure M 0 μ) (q : ℝ) (hq : q ∈ Set.Icc 1 (pstar / 2)) :
      Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop
        (𝓝 (ξ (2 * q) - γ * q)) := by
    obtain ⟨m, hm, hS, -⟩ := (H₂ M hM hrot μ hμ e he).2.1 q hq.1 (by linarith [hq.2])
    have := tendsto_nhds_unique hS (hξ e he (2 * q) (by linarith [hq.1]) (by linarith [hq.2])).1
    rwa [← this, add_sub_cancel_right]
  have hexp (q : ℝ) (hq : q ∈ Set.Icc 1 (pstar / 2)) : IsDissipationExponent M q (ξ (2 * q) - γ * q) := fun μ hμ ↦
    Common.qicommon_tendsto_logRate (.of_forall fun k ↦
      let hk := (H₂ M hM hrot μ hμ e he).1 q hq.1 (by linarith [hq.2]) (k + 2) (by omega)
      ⟨hk.1, hk.2.1⟩) (hD μ hμ q hq)
  have h1 : (1 : ℝ) ∈ Set.Icc 1 (pstar / 2) := ⟨le_rfl, by linarith⟩
  refine ⟨ξ, fun q hq ↦ ⟨hexp q hq, fun x hx ↦ EReal.coe_injective (tendsto_nhds_unique (hx μ₀ hμ₀) (hexp q hq μ₀ hμ₀)),
    fun e' he' ↦ (hξ e' he' (2 * q) (by linarith [hq.1]) (by linarith [hq.2])).1⟩, ?_,
    hconv.subset (Set.Icc_subset_Icc_right hp₁) (convex_Icc _ _),
    fun p hp ↦ (le_max_left _ _).trans (hbd p hp.1 (hp.2.trans hp₁)).1, hlast⟩
  have := tendsto_nhds_unique (hD μ₀ hμ₀ 1 h1) (H₂ M hM hrot μ₀ hμ₀ e he).2.2
  simp only [mul_one] at this
  linarith

/-- **Theorem 3.1(a).** On `[1, p_*/2]` the exponents `μ_q` exist, are unique, convex and nondecreasing, with `μ_1 = 0`; the
bound for `1 < q ≤ 1 + h^{-1/2}/2`; the right derivative `m` at `1`, its characterization as the infimum of the chord
slopes and its bound. The last clause is the relation `μ_q + γq = ξ_{2q}` with the growth of the structure function. -/
theorem exists_dissipationExponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∃ μe : ℝ → ℝ,
        (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        ConvexOn ℝ (Set.Icc 1 (pstar / 2)) μe ∧ MonotoneOn μe (Set.Icc 1 (pstar / 2)) ∧
        μe 1 = 0 ∧
        (∀ q : ℝ, 1 < q → q ≤ 1 + h ^ (-(1 / 2 : ℝ)) / 2 →
          μe q ≤ 2 * γ * q * (q - 1) / (d + 2) + 2 * C * γ * (q - 1) * h ^ (-(1 / 2 : ℝ))) ∧
        (∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
          IsGLB ((fun q ↦ μe q / (q - 1)) '' Set.Ioc 1 (pstar / 2)) m ∧
          0 ≤ m ∧ m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ))) ∧
        ∀ q ∈ Set.Icc 1 (pstar / 2), ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (μe q + γ * q)) := by
  obtain ⟨γB, crg, C, hγB, hcrg, hC, H⟩ := exists_exponents d hd cstar hcstar κ hκ
  refine ⟨γB, crg, C, hγB, hcrg, hC, fun γ hγ hle ↦ ?_⟩
  intro h pstar
  obtain ⟨h4, H⟩ := H γ hγ hle
  refine ⟨h4, fun M hM hrot ↦ ?_⟩
  obtain ⟨ξ, hex, h2, hconv, hlow, hup⟩ := H M hM hrot
  have h4' : 4 ≤ pstar := h4
  have hh : 0 < h := pos_of_mul_pos_right (Zero.qizero_pos_of_rpow_neg_half_pos
    (pos_of_mul_pos_right (four_pos.trans_le h4) hcrg.le)) hγ.le
  have h1 : ξ (2 * 1) - γ * 1 = 0 := by rw [mul_one, mul_one, h2, sub_self]
  have hc : ConvexOn ℝ (Set.Icc 1 (pstar / 2)) fun q ↦ ξ (2 * q) - γ * q := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have := hconv.2 (x := 2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y := 2 * y)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rw [show 2 * (a * x + b * y) = a * (2 * x) + b * (2 * y) by ring]
    linarith
  have hbound : ∀ q : ℝ, 1 < q → q ≤ 1 + h ^ (-(1 / 2 : ℝ)) / 2 →
      ξ (2 * q) - γ * q ≤ 2 * γ * q * (q - 1) / (d + 2) + 2 * C * γ * (q - 1) * h ^ (-(1 / 2 : ℝ)) := by
    intro q hq hq'
    have := hup (2 * (q - 1)) (by linarith) (by linarith)
    rw [show 2 + 2 * (q - 1) = 2 * q by ring] at this
    have hA : growthExponent d (2 * q) = q + 2 * q * (q - 1) / (d + 2) := by
      unfold growthExponent
      field_simp
      ring
    rw [hA] at this
    linear_combination this
  obtain ⟨hmono, m, hm, hglb, hm0⟩ := convexOn_slopes_at_one (by linarith) hc h1 fun q hq ↦ by
    have := hlow (2 * q) ⟨by linarith [hq.1], by linarith [hq.2]⟩
    linarith
  refine ⟨fun q ↦ ξ (2 * q) - γ * q, fun q hq ↦ ⟨(hex q hq).1, (hex q hq).2.1⟩, hc, hmono, h1, hbound,
    ⟨m, hm, hglb, hm0, ?_⟩, fun q hq e' he' ↦ by simpa only [sub_add_cancel] using (hex q hq).2.2 e' he'⟩
  have hlim : Tendsto (fun q : ℝ ↦ 2 * γ * q / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ))) (𝓝[>] 1)
      (𝓝 (2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)))) := by
    have : ContinuousAt (fun q : ℝ ↦ 2 * γ * q / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ))) 1 := by fun_prop
    simpa only [ContinuousAt, mul_one] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hm hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (show 1 < 1 + h ^ (-(1 / 2 : ℝ)) / 2 by linarith [Real.rpow_pos_of_pos hh (-(1 / 2))])]
    with q hq
  have hq1 : 0 < q - 1 := sub_pos.2 hq.1
  rw [div_le_iff₀ hq1]
  refine (hbound q hq.1 hq.2).trans_eq ?_
  ring

end ScalarMultifractal.Dimension.Lower
