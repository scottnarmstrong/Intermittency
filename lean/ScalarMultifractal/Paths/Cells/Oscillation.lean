module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.IsInviscidLimit
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Inviscid.Limit.Uniform

import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Oscillation.Limit.Lip
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Zero.Corollaries.Diff
import LagrangianIntermittency.Paths.Measurable.Solution
import ScalarMultifractal.Paths.Rate.Selection

/-!
# The oscillations at a positive viscosity and at zero viscosity

`sections/12-paths.tex:62`: `|M(U; u^ν_0[ξ]) - M(U; u⁰_0[ξ])| ≤ 3^{-l} ‖u^ν_0[ξ] - u⁰_0[ξ]‖_{L^∞}` for a cube `U` of
scale `l` in `□_0`, and the same comparison for the weighted sums of the `p`-th moments. The distance of the solutions
is bounded by the selection supremum `ivlim_osc`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Paths.Cells

variable {d : ℕ} [NeZero d]

/-- The oscillation of `u^ν_0[ξ]` in a cube of scale `l`, against that of the inviscid limit. -/
private theorem cubeOscillation_le_add (M : ABKModel d) {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) (ν : {v : ℝ // 0 < v}) (hS : ivlim_osc 0 ξ ω ν.1 ≠ ⊤) {c : Vec d} {l : ℤ}
    (hsub : cube c l ⊆ cube 0 0) :
    cubeOscillation (cube c l) l (ivlim_sol 0 ξ ω ν) ≤
      cubeOscillation (cube c l) l u + (3 : ℝ) ^ (-l) * (ivlim_osc 0 ξ ω ν.1).toReal := by
  have hm := measurableSet_cube c l
  have hb := (cube_isDomain c l).2.1
  have hv := volume_cube_pos c l
  have hvt := (volume_cube_lt_top c l).ne
  obtain ⟨h1, -, h2⟩ := Paths.isContinuousRep_continuousSolution { M with nu := ν.1, nu_pos := ν.2 } 0 ξ ω
  have h2' := ae_restrict_of_ae_restrict_of_subset hsub h2
  have hf : MemLp (ivlim_sol 0 ξ ω ν) 2 (volume.restrict (cube c l)) :=
    (exosc_memLp_of_continuous hm hb h1).ae_eq h2'
  have hg : MemLp u 2 (volume.restrict (cube c l)) := exosc_memLp_of_continuous hm hb hu.1
  have h3 : ∀ᵐ x ∂volume.restrict (cube c l), |ivlim_sol 0 ξ ω ν x - u x| ≤ (ivlim_osc 0 ξ ω ν.1).toReal := by
    filter_upwards [h2', ae_restrict_mem hm] with x hx hxc
    have h := ENNReal.toReal_mono hS
      (Rate.enorm_continuousSolution_sub_inviscid_le M hu (ν := ν) (t := ν) le_rfl (subset_closure (hsub hxc)))
    rw [toReal_enorm, Real.norm_eq_abs, hx] at h
    exact h
  have h4 := (le_abs_self _).trans (exosc_oscillation_sub_le hm (ENNReal.toReal_pos hv.ne' hvt) hvt l hf hg)
  have h5 := mul_le_mul_of_nonneg_left (normalizedL2On_le_of_ae_abs_le hv hvt ENNReal.toReal_nonneg (hf.sub hg) h3)
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-l))
  exact sub_le_iff_le_add'.1 (h4.trans h5)

/-- **The weighted oscillation moments at the viscosity `ν`**, with weights of sum at most `W`: those at zero viscosity
plus the moment of the selection supremum. -/
theorem lintegral_sum_oscillation_le (M : ABKModel d) {p : ℝ} (hp : 0 < p) {ξ : Vec d}
    (hu : ∀ᵐ ω ∂M.P.toMeasure, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω)) (ν : {v : ℝ // 0 < v})
    {ι : Type*} (Z : Finset ι) (w : ι → ℝ) (c : ι → Vec d) (l : ℤ) {W : ℝ}
    (hW : 0 < W) (hw : ∀ z ∈ Z, 0 ≤ w z) (hw1 : ∑ z ∈ Z, w z ≤ W)
    (hsub : ∀ z ∈ Z, cube (c z) l ⊆ cube 0 0) :
    ∫⁻ ω, ENNReal.ofReal (∑ z ∈ Z, w z * cubeOscillation (cube (c z) l) l (ivlim_sol 0 ξ ω ν) ^ p) ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 ^ p) * (∫⁻ ω, ENNReal.ofReal (∑ z ∈ Z, w z *
          cubeOscillation (cube (c z) l) l (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure +
        ENNReal.ofReal (W * ((3 : ℝ) ^ (-l)) ^ p) * ∫⁻ ω, ivlim_osc 0 ξ ω ν.1 ^ p ∂M.P.toMeasure) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-l) := by positivity
  have hO (U : Set (Vec d)) (f : Vec d → ℝ) : 0 ≤ cubeOscillation U l f := exosc_cubeOscillation_nonneg _ _ _
  have hSm : Measurable fun ω ↦ ENNReal.ofReal (W * ((3 : ℝ) ^ (-l)) ^ p) * ivlim_osc 0 ξ ω ν.1 ^ p :=
    ((ivlim_measurable_osc ξ ν.1).pow_const p).const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ hSm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hu.mono fun ω hω ↦ ?_)
  by_cases hS : ivlim_osc 0 ξ ω ν.1 = ⊤
  · rw [hS, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set s := (ivlim_osc 0 ξ ω ν.1).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsum : 0 ≤ ∑ z ∈ Z, w z * cubeOscillation (cube (c z) l) l (inviscidSolution 0 ξ ω) ^ p :=
    Finset.sum_nonneg fun z hz ↦ mul_nonneg (hw z hz) (Real.rpow_nonneg (hO _ _) _)
  rw [← ENNReal.ofReal_toReal hS, ENNReal.ofReal_rpow_of_nonneg hs0 hp.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hsum (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : ∀ z ∈ Z, w z * cubeOscillation (cube (c z) l) l (ivlim_sol 0 ξ ω ν) ^ p ≤
      2 ^ p * (w z * cubeOscillation (cube (c z) l) l (inviscidSolution 0 ξ ω) ^ p) +
        w z * (2 ^ p * (((3 : ℝ) ^ (-l)) ^ p * s ^ p)) := fun z hz ↦ by
    have h := (Real.rpow_le_rpow (hO _ _) (cubeOscillation_le_add M hω ν hS (hsub z hz)) hp.le).trans
      (zcor_rpow_add_le (hO _ _) (mul_nonneg h3.le hs0) hp)
    rw [Real.mul_rpow h3.le hs0] at h
    exact (mul_le_mul_of_nonneg_left h (hw z hz)).trans_eq (by ring)
  refine (Finset.sum_le_sum hz).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_add]
  exact add_le_add_right ((mul_le_mul_of_nonneg_right hw1 (by positivity)).trans_eq (by ring)) _

end ScalarMultifractal.Paths.Cells
