module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.exists_inviscidExponent
public import IntermittentField.Frozen.dissipationMoment_exponent
public import IntermittentField.Frozen.exists_isEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Zero.Exponents.Basic
import IntermittentField.Exponents.Existence.UnitVec

/-! Proof of the theorem `QuenchedIntermittency.inviscidExponents_wellDefined`
(`sections/01-statements.tex:66, 87-91`): the constants are the minimum of the thresholds and of
`c_rg` and the maximum of the constants `C` of *The intermittent field*, Theorems 3.1(d), 3.4(b),
3.4(d); the `EReal` limits come from the real limits of *The intermittent field* by
`qicommon_tendsto_logRate`, uniqueness from uniqueness of limits in `EReal`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open QuenchedIntermittency.Common QuenchedIntermittency.Zero

namespace QuenchedIntermittency.Provider

theorem inviscidExponents_wellDefined (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃! x : ℝ, IsInviscidExponent M p x) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃! x : ℝ, IsDissipationExponent M q x) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ x y : ℝ,
          IsDissipationExponent M q x → IsInviscidExponent M (2 * q) y → x = y - γ * q) ∧
        ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ x : ℝ, IsInviscidExponent M p x →
          |x - γ * growthExponent d p| ≤ C * h⁻¹ * γ * growthExponent d p := by
  obtain ⟨γB₁, crg₁, C₁, hγ₁, hcrg₁, hC₁, H₁⟩ :=
    IntermittentField.exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γB₂, crg₂, C₂, hγ₂, hcrg₂, hC₂, H₂⟩ :=
    IntermittentField.dissipationMoment_exponent d hd cstar hcstar κ hκ
  obtain ⟨γA, hγA, HA⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min (min γB₁ γB₂) γA, min crg₁ crg₂, max C₁ C₂, by positivity, by positivity,
    by positivity, fun γ hγ hle ↦ ?_⟩
  have hl1 : γ ≤ γB₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hl2 : γ ≤ γB₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hl3 : γ ≤ γA := hle.trans (min_le_right _ _)
  obtain ⟨h4₁, Cpγ₁, K₁⟩ := H₁ γ hγ hl1
  obtain ⟨h4₂, Cpγ₂, K₂⟩ := H₂ γ hγ hl2
  dsimp only
  set h : ℝ := (blockLength κ γ : ℝ) with hhd
  set pstar : ℝ := min crg₁ crg₂ * (γ * h) ^ (-(1 / 2 : ℝ)) with hpd
  have hκ0 : 0 < κ := by linarith [hκ.1]
  have hh0 : (0 : ℝ) ≤ h := Int.cast_nonneg (Int.ceil_nonneg (by positivity))
  have hh : 0 < h := by
    refine lt_of_le_of_ne hh0 fun h0 ↦ ?_
    have := h4₁
    rw [← h0] at this
    simp at this
    norm_num at this
  have hX : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
  have hps₁ : pstar ≤ crg₁ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hX
  have hps₂ : pstar ≤ crg₂ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hX
  refine ⟨?_, fun M hM hrot ↦ ?_⟩
  · rcases min_choice crg₁ crg₂ with e | e
    · simpa only [pstar, e] using h4₁
    · simpa only [pstar, e] using h4₂
  obtain ⟨ξ, hξ, -, -, hbd, -⟩ := K₁ M hM hrot
  obtain ⟨e0, he0⟩ := exexist_unit_vec d hd
  have hInv : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → IsInviscidExponent M p (ξ p) := by
    intro p hp2 hpp e' he'
    have hp' : p ≤ crg₁ * (γ * h) ^ (-(1 / 2 : ℝ)) := hpp.trans hps₁
    obtain ⟨hT, -⟩ := hξ e' he' p hp2 hp'
    have hpos : 0 < ξ p :=
      lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (hbd p hp2 hp').1)
    exact qicommon_tendsto_logRate ((hT.eventually (lt_mem_nhds hpos)).mono fun k hk ↦
      qiexp_pos_of_logb_div_pos hk) hT
  have hInvEq : ∀ (p x y : ℝ), IsInviscidExponent M p x → IsInviscidExponent M p y → x = y :=
    fun p x y hx hy ↦ EReal.coe_injective (tendsto_nhds_unique (hx e0 he0) (hy e0 he0))
  obtain ⟨μ0, hμ0⟩ := (HA γ hγ hl3 M hM hrot).1 0
  have hDiss : ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → IsDissipationExponent M q (ξ (2 * q) - γ * q) := by
    intro q hq1 hq2 μ hμ
    have hq₁ : 2 * q ≤ crg₁ * (γ * h) ^ (-(1 / 2 : ℝ)) := by linarith
    have hq₂ : q ≤ crg₂ * (γ * h) ^ (-(1 / 2 : ℝ)) / 2 := by linarith
    obtain ⟨hD, hμq, -⟩ := (K₂ M hM hrot μ hμ e0 he0)
    obtain ⟨μq, hT, hS, -⟩ := hμq q hq1 hq₂
    have hξq := tendsto_nhds_unique hS (hξ e0 he0 (2 * q) (by linarith) hq₁).1
    have : ξ (2 * q) - γ * q = μq := by linarith
    rw [this]
    exact qicommon_tendsto_logRate (Eventually.of_forall fun k ↦
      ⟨(hD q hq1 hq₂ _ (by omega)).1, (hD q hq1 hq₂ _ (by omega)).2.1⟩) hT
  have hDissEq : ∀ (q x y : ℝ), IsDissipationExponent M q x → IsDissipationExponent M q y →
      x = y :=
    fun q x y hx hy ↦ EReal.coe_injective (tendsto_nhds_unique (hx μ0 hμ0) (hy μ0 hμ0))
  refine ⟨fun p hp2 hpp ↦ ⟨ξ p, hInv p hp2 hpp, fun y hy ↦ hInvEq p y _ hy (hInv p hp2 hpp)⟩,
    fun q hq1 hq2 ↦ ⟨_, hDiss q hq1 hq2, fun y hy ↦ hDissEq q y _ hy (hDiss q hq1 hq2)⟩,
    fun q hq1 hq2 x y hx hy ↦ ?_, fun p hp2 hpp x hx ↦ ?_⟩
  · have h1 := hDissEq q x _ hx (hDiss q hq1 hq2)
    have h2 := hInvEq (2 * q) y _ hy (hInv (2 * q) (by linarith) (by linarith))
    rw [h1, h2]
  · rw [← hInvEq p _ x (hInv p hp2 hpp) hx]
    have hp' : p ≤ crg₁ * (γ * h) ^ (-(1 / 2 : ℝ)) := hpp.trans hps₁
    have hb := hbd p hp2 hp'
    have hlo := (le_max_right _ _).trans hb.1
    have hup := hb.2
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have hA : 0 ≤ growthExponent d p := by
      unfold growthExponent
      positivity
    have hC : C₁ / h ≤ max C₁ C₂ / h := div_le_div_of_nonneg_right (le_max_left _ _) hh0
    have hγA : 0 ≤ γ * growthExponent d p := by positivity
    have e1 : max C₁ C₂ * h⁻¹ * γ * growthExponent d p =
        max C₁ C₂ / h * (γ * growthExponent d p) := by ring
    have hm := mul_le_mul_of_nonneg_right hC hγA
    rw [abs_le, e1]
    constructor <;> nlinarith [hlo, hup]

end QuenchedIntermittency.Provider
