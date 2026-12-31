module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.Convex.Function
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import IntermittentField.Block.Factors.Scales
import IntermittentField.Exponents.Existence.Cells
import IntermittentField.Exponents.Existence.Holder
import QuenchedIntermittency.Ext.UpdB.Extended.Range
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Rates
import QuenchedIntermittency.Frozen.no_flat_zones_and_centralNinthLimit_v2
import QuenchedIntermittency.Zero.Limits.Stages

/-! # The events of Step 9 for one law

`sections/12-order.tex:540-554` (Steps 9b-9d of the proof of Theorem 3.19), at one intensity below a
threshold which depends on the data only: the exponents on `[2, γ^{-3/4}]` with the upper bound for
all slopes on one event, positivity of the energy of every slope for the laws of Theorem 3.7, and
the lower bound of `A⁻(r)` by a secant of the exponents.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Step 4 at `δ = 1/4` as used in Step 9: the exponents `ξ_p` for `p ∈ [2, γ^{-3/4}]`, convex with
`ξ_p / p` nondecreasing, and almost surely `Q⁺(p;ξ) ≤ ξ_p` for all these `p` and every unit `ξ`. -/
theorem orderSep_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf : ℝ → ℝ, ConvexOn ℝ (Set.Icc 2 (γ ^ (-(3 / 4 : ℝ)))) ξf ∧
        (∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))), ∀ x : ℝ,
          IsInviscidExponent M p x ↔ x = ξf p) ∧
        MonotoneOn (fun p ↦ ξf p / p) (Set.Icc 2 (γ ^ (-(3 / 4 : ℝ)))) ∧
        (∃ μ, IsEnergyMeasure M 0 μ) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))),
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          upperLogRate (fun k ↦ ENNReal.ofReal
            (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤ (ξf p : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, -, H⟩ := inviscidExponent_extended_range d hd cstar hcstar
  obtain ⟨γA, hγA, H⟩ := H (1 / 4) (by norm_num) (by norm_num)
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨hint, ξf, hξ, hcv, -, hmono, -, -, hex, H⟩ := (H γ hγ hle).2 M hM hrot
  rw [show (-1 + 1 / 4 : ℝ) = -(3 / 4) by norm_num] at hξ hcv hmono H
  obtain ⟨μ, hμ⟩ := hex
  refine ⟨hint, ξf, hcv, hξ, hmono, ⟨μ, hμ⟩, (H μ hμ).2.mono fun ω hω p hp ξ hξ₁ ↦ ?_⟩
  exact Zero.qizero_limsup_spatial (two_pos.trans_le hp.1) (hω.1 p hp) hξ₁

/-- For a law with the property (AN) or a Gaussian component, almost surely every slope has positive
energy on `A_*` (Step 9c, by Theorem 3.7(c)). -/
theorem orderSep_energy_pos (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) := by
  obtain ⟨γA, hγA, H⟩ := no_flat_zones_and_centralNinthLimit_v2 d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot hlaw μ hμ ↦ ?_⟩
  obtain ⟨_, _, _, _, hex, H'⟩ := H γ hγ hle M hM hrot hlaw
  have hμs (m : ℤ) : ∃ ν, IsEnergyMeasure M m ν ∧ (m = 0 → ν = μ) := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨μ, hμ, fun _ ↦ rfl⟩
    · exact (hex m).imp fun ν hν ↦ ⟨hν, fun h ↦ (hm h).elim⟩
  choose ν hν hν₀ using hμs
  have hU := cube_isDomain (0 : Vec d) (-2)
  filter_upwards [H' ν hν] with ω hω ξ hξ
  have h := ((hω.2 0 ξ hξ).2 ⟨cube 0 (-2), hU.1⟩ hU.2.2 (by simp)).2.2.1
  rwa [hν₀ 0 rfl] at h

/-- Almost surely, every slope in the condition of Theorem 3.19(b) has positive energy on `A_*`: the
condition is this positivity, or the law has the property (AN) or a Gaussian component (Step 9c). -/
theorem orderSep_active_energy_pos (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) ∨ HasPropertyAN M ∨
          ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
        0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) := by
  obtain ⟨γA, hγA, H⟩ := orderSep_energy_pos d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  by_cases hlaw : HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG
  · exact (H γ hγ hle M hM hrot hlaw μ hμ).mono fun ω h ξ hξ₁ _ ↦ h ξ hξ₁
  · exact Eventually.of_forall fun ω ξ _ h ↦ h.resolve_right hlaw

/-- The lower bound of Step 9d: `A⁻(r) ≥ ξ_b + (r - b)(ξ_b - ξ_a)/(b - a)` for every real `r > b`, by
Hölder's inequality at each depth. -/
theorem orderSep_lowerLogRate_structureFn_ge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ a b r x y : ℝ, 0 < a → a < b → b < r →
        IsInviscidExponent M a x → IsInviscidExponent M b y →
        ((y + (r - b) * ((y - x) / (b - a)) : ℝ) : EReal) ≤
          lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega)) := by
  obtain ⟨γA, hγA, H⟩ := exexist_cells d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he a b r x y ha hab hbr hx hy ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hra : 0 < r - a := sub_pos.2 (hab.trans hbr)
  have hθ₀ : 0 < (b - a) / (r - a) := div_pos hba hra
  have hθ₁ : (b - a) / (r - a) < 1 := (div_lt_one hra).2 (by linarith only [hbr])
  have hθ : (b - a) / (r - a) * r + (1 - (b - a) / (r - a)) * a = b := by
    field_simp
    ring
  refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
    (lowerLogRate_ge_of_interpolation hθ₀ hθ₁ (fun k ↦ ?_) (hx e' he) (hy e' he))
  · field_simp
    ring
  · obtain ⟨ι, _, _, g, hg₀, hgm, hS⟩ := H γ hγ hle M hM hrot e' ((k : ℤ) + 2) (by omega)
    have h := exexistMom_convex (μ := M.P.toMeasure) g hg₀ hgm (ha.trans (hab.trans hbr)) ha hθ₀ hθ₁
    rwa [hθ, ← hS, ← hS, ← hS] at h

end QuenchedIntermittency
