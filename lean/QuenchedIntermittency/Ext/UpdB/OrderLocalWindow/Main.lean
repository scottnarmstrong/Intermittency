module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.WindowDepth
public import QuenchedIntermittency.Frozen.Defs.criticalCoeff
public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import QuenchedIntermittency.Lower.Cells.Good
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Viscosity
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import QuenchedIntermittency.Ext.UpdB.OrderSecond.SmallOrders
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Truncated
import QuenchedIntermittency.Ext.UpdB.OrderSecond.TruncatedMoments

/-! # The lower window bound without the molecular condition

`sections/12-order.tex:494-513` (Step 8.4), in the two cases of Step 8. The convention is that of `qiwinlowB_window`:
the window has scale `l + 2`, its inner cube scale `l`, and the distinguished cell `J` has the scale `l - 5` and the
index `uJ`; so the window `W` of the paper has scale `l + 2`. The depth of the inner scale is
`k_in = max (2 h) ⌈C₆ p⌉ + 2`, `C₆ = max 10 ((2 / d) log₃ (400 d C₅))`, where `C₅` is the constant of the second
moments of Step 8.2 or 8.3. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- For depths `N < 4 L₀` the truncated average at `ν = 0` is the spatial average. -/
private theorem inviscidTruncatedAvg_eq_spatialAvg {d : ℕ} [NeZero d] {L₀ : ℕ} (M₀ a p : ℝ) {N : ℤ} (hN : 2 ≤ N)
    (hL : N < 4 * (L₀ : ℤ)) (ζ : Vec d) (ω : ℤ → ShellField d) :
    inviscidTruncatedAvg L₀ M₀ a p N ζ ω = inviscidSpatialAvg p 0 (-N) (by omega) ζ ω := by
  unfold inviscidTruncatedAvg orderTruncatedCellAvg inviscidSpatialAvg
  simp only [not_le.2 hL, ite_false, one_mul]
  rfl

/-- **(e.win.lower) at the wide orders, case (a).** The constant `Creg` depends on the data. For
`Λ < min (d / (2 Creg)) (√(d / (2 Creg log 3)))` there are `C₅` and `cw`, which depend on the data and `Λ`,
such that at every order `2 ≤ p ≤ Λ γ ^ (-1/2)`, for every `N` and all `ν` which are small depending on `N`,
the far-cell moment of every window of scale `l + 2`, `-N + k_in ≤ l + 2 ≤ 0`, is at least `cw ^ p` times the
structure function for all unit slopes, with probability at least `1 - 1/500`. -/
theorem order_window_lower_small_orders (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ} (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ Λ : ℝ, 0 < Λ →
      Λ < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) →
    ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γw : ℝ, 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ e' : Vec d, vecNorm e' = 1 →
      let kin : ℤ := max (2 * blockLength κ γ) ⌈OrderLocalWindow.windowDepthConst d C₅ * p⌉ + 2
      ∀ N : ℕ, ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ → ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l),
        -(N : ℤ) + kin ≤ l + 2 → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
          M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
            hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500) := by
  obtain ⟨Creg, hCreg, H⟩ := inviscidSpatialAvg_sq_le_of_small_order d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, Hdir⟩ := order_inviscid_directions d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, Hlim⟩ := order_tendsto_truncatedAvg d hd cstar hcstar
  refine ⟨Creg, hCreg, fun Λ hΛ hΛlow ↦ ?_⟩
  obtain ⟨C₅, hC₅, γ₁, hγ₁, H⟩ := H Λ hΛ hΛlow
  obtain ⟨cw, hcw, γ₀, hγ₀, Hwin⟩ := OrderLocalWindow.exists_window_le_of_unit_tests d hd hcstar hκ hΛ hC₅
  refine ⟨C₅, hC₅, cw, hcw, min (min γ₀ γ₁) (min γ₂ γ₃), by positivity, ?_⟩
  intro γ hγ hle M hM hR p hp e' he
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hle
  have hp0 : 0 ≤ p := zero_le_two.trans hp.1
  refine Hwin γ hγ h₀ M hM hR p hp e' he
    (fun ν N ζ ω ↦ viscousTruncatedAvg ν.2 (10 + N.toNat) 1 0 p N ζ ω)
    (fun N ζ ω ↦ inviscidTruncatedAvg (10 + N.toNat) 1 0 p N ζ ω)
    (fun ν N hN ζ _ ↦ measurable_viscousTruncatedAvg_sigmaLE M ν.2 (by omega) 1 0 p hN ζ)
    (fun ν N ζ ω ↦ viscousTruncatedAvg_nonneg ν.2 _ _ _ _ _ _ _)
    (fun ν N _ ζ ω ↦ viscousTruncatedAvg_le ν.2 _ _ _ _ _ _ _)
    (fun N hN ζ _ ↦ Hlim γ hγ h₃ M hM hR _ (by omega) 1 0 p hp0 N hN ζ) fun N hN ζ hζ ↦ ?_
  simp only [inviscidTruncatedAvg_eq_spatialAvg 1 0 p hN (show N < 4 * ((10 + N.toNat : ℕ) : ℤ) by omega) ζ]
  refine ⟨le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    (Hdir γ hγ h₂ M hM hR e' ζ he hζ p hp.1 N hN).1, H γ hγ h₁ M hM hR p hp e' ζ he hζ N hN⟩
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by norm_num)

/-- **(e.win.lower) at the wide orders, case (b)**, from the lower scale inequality `hlow` of Step 6 (the first
conclusion of its theorem). For a profile `Υ` and `0 < Λ₀ ≤ Λ`, the constants `C₅` and `cw` and the threshold for
`γ` depend on the data, `Υ`, `Λ₀` and `Λ`. The bound holds for every law with the profile `Υ` and `Λ < Λ_c`, at the
orders `Λ₀ γ ^ (-1/2) ≤ p ≤ Λ γ ^ (-1/2)`. The local variables are the truncated averages of Step 8.3. -/
theorem order_window_lower_below_critical (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ} (hκ : 2 / 3 < κ ∧ κ < 1)
    (hlow : ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ < Λ₁ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ cm : ℝ, 0 < cm ∧ cm ≤ 1 ∧ ∃ γlo : ℝ, 0 < γlo ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γlo →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      ∀ t ∈ Set.Icc Λ₀ Λ₁, ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s →
        ∀ hs : s ≤ N - 2,
          ENNReal.ofReal (cm ^ (t * γ ^ (-(1 / 2 : ℝ))) * (3 : ℝ) ^ ((1 - ε) * strainProfile cstar
              (ShellField.zeroShellLaw M.P) ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩ t * s)) *
            inviscidStructureFn M e' (t * γ ^ (-(1 / 2 : ℝ))) (N - s) (by omega) ≤
          inviscidStructureFn M e' (t * γ ^ (-(1 / 2 : ℝ))) N hN)
    (Υ : ℝ → ℝ) {Λ₀ Λ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) :
    ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γw : ℝ, 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      have hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P) := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      strainProfile cstar (ShellField.zeroShellLaw M.P) hρ = Υ →
      (Λ : EReal) < criticalCoeff cstar (ShellField.zeroShellLaw M.P) hρ →
      ∀ p ∈ Set.Icc (Λ₀ * γ ^ (-(1 / 2 : ℝ))) (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ e' : Vec d, vecNorm e' = 1 →
      let kin : ℤ := max (2 * blockLength κ γ) ⌈OrderLocalWindow.windowDepthConst d C₅ * p⌉ + 2
      ∀ N : ℕ, ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ → ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l),
        -(N : ℤ) + kin ≤ l + 2 → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
          M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
            hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500) := by
  have hΛ' : 0 < Λ := hΛ₀.trans_le hΛ
  by_cases hΥ : ∃ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ),
      strainProfile cstar ρ hρ = Υ ∧ (Λ : EReal) < criticalCoeff cstar ρ hρ
  swap
  · refine ⟨1, le_rfl, 1, by norm_num, 1, one_pos, fun γ _ _ M hM hRot ↦ ?_⟩
    intro hρ h₁ h₂
    exact absurd ⟨_, hρ, h₁, h₂⟩ hΥ
  obtain ⟨ρ, hρ, hρΥ, hρc⟩ := hΥ
  have hΛc : Λ * deriv Υ Λ - Υ Λ < d := hρΥ ▸ order_legendre_lt_of_lt_criticalCoeff hρ hΛ'.le hρc
  obtain ⟨L₀, hL₀, ε₁, -, -, M₀, -, C₅, hC₅, γ₁, hγ₁, H⟩ :=
    order_truncated_moments_of_lower_profile d hd cstar hcstar hlow ⟨ρ, hρ, hρΥ⟩ hΛ₀ hΛ hΛc
  obtain ⟨γ₂, hγ₂, Hlim⟩ := order_tendsto_truncatedAvg d hd cstar hcstar
  obtain ⟨cw, hcw, γ₀, hγ₀, Hwin⟩ := OrderLocalWindow.exists_window_le_of_unit_tests d hd hcstar hκ hΛ' hC₅
  refine ⟨C₅, hC₅, cw, hcw, min γ₀ (min γ₁ γ₂), by positivity, ?_⟩
  intro γ hγ hle M hM hRot hρ' hprof _ p hp e' he
  simp only [le_min_iff] at hle
  obtain ⟨h₀, h₁, h₂⟩ := hle
  have hγp : 0 < γ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hγ _
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = p / γ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hplam : p = lam * γ ^ (-(1 / 2 : ℝ)) := by rw [hlam, div_mul_cancel₀ _ hγp.ne']
  have hlamI : lam ∈ Set.Icc Λ₀ Λ := by
    rw [hlam]
    exact ⟨(le_div_iff₀ hγp).2 hp.1, (div_le_iff₀ hγp).2 hp.2⟩
  have Hm := H γ hγ h₁ M hM hRot hprof lam hlamI
  dsimp only at Hm
  rw [← hplam] at Hm
  have hp2 : 2 ≤ p := (Hm e' e' he he 2 le_rfl).1
  exact Hwin γ hγ h₀ M hM hRot p ⟨hp2, hp.2⟩ e' he
    (fun ν N ζ ω ↦ viscousTruncatedAvg ν.2 L₀ M₀ ((deriv Υ lam + ε₁) * Real.sqrt γ) p N ζ ω)
    (fun N ζ ω ↦ inviscidTruncatedAvg L₀ M₀ ((deriv Υ lam + ε₁) * Real.sqrt γ) p N ζ ω)
    (fun ν N hN ζ _ ↦ measurable_viscousTruncatedAvg_sigmaLE M ν.2 hL₀ _ _ p hN ζ)
    (fun ν N ζ ω ↦ viscousTruncatedAvg_nonneg ν.2 _ _ _ _ _ _ _)
    (fun ν N _ ζ ω ↦ viscousTruncatedAvg_le ν.2 _ _ _ _ _ _ _)
    (fun N hN ζ _ ↦ Hlim γ hγ h₂ M hM hRot _ hL₀ _ _ p (zero_le_two.trans hp2) N hN ζ)
    fun N hN ζ hζ ↦ (Hm e' ζ he hζ N hN).2

end QuenchedIntermittency
