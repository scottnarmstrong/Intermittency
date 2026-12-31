module

public import AZCondensed.Maximal.Recursion.Drift
public import AZCondensed.Maximal.Recursion.WitnessMoment
public import AZCondensed.Frozen.Defs.harmonicCubeFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The common restriction witness -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- Lemma 6.2 (witness). The same measurable variable controls the slope, change of forcing, and
remainder for every normalized pair. The formula holds almost surely when the error sum is
represented by a measurable version. -/
theorem restriction_joint_witness_of_inputs (M : ABKModel d) (y z : Vec d) (j i : ℤ)
    (hij : i ≤ j) (C Cₓ γ q : ℝ) (hC : 1 ≤ C) (hγ : 0 < γ) (hq : 1 ≤ q)
    (D : (ℤ → ShellField d) → ℝ) (hDm : Measurable D)
    (hD : ∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω)
    (hXm : AEMeasurable (restrictionErrorSum M z i j) M.P.toMeasure)
    (restriction_error_sum_moment_le :
      (∫⁻ ω, restrictionErrorSum M z i j ω ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)) ≤
        ENNReal.ofReal (Cₓ * Real.sqrt (q * γ)))
    (restriction_estimates :
      let W := cube y j
      let V := cube z i
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
        IsNormalizedPair M j W (coeffField M.nu j ω) u g →
        let g' := restrictionForcing M i j V ω u.toFun g
        let ξ := affineSlope z i u.toFun
        let v := harmonicCubeFun M z i ω ξ
        let X := restrictionErrorSum M z i j ω
        let B := ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D ω)
        let r := (3 : ℝ) ^ (-((j : ℝ) - i) / 4)
        ENNReal.ofReal (vecNorm ξ) +
          (⨆ l : {l : ℤ // i ≤ l ∧ l < j},
            ENNReal.ofReal (oscillationScaled l.1 (cube z l.1) u.toFun)) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2)) *
            holderSeminormOn V (1 / 2) (shrinkingAverageLimit u.toFun) ≤ B ∧
        sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤ B * X ∧
        ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
          B * (ENNReal.ofReal r + X)) :
    let W := cube y j
    let V := cube z i
    ∃ B : (ℤ → ShellField d) → ℝ, Measurable B ∧
      ∀ᵐ ω ∂M.P.toMeasure,
        B ω = restrictionWitness C γ q j i D (fun ω' ↦ (restrictionErrorSum M z i j ω').toReal) ω ∧
        1 ≤ B ω ∧
        ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u g →
          let ξ := affineSlope z i u.toFun
          let v := harmonicCubeFun M z i ω ξ
          let g' := restrictionForcing M i j V ω u.toFun g
          sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
            ENNReal.ofReal (Real.sqrt (q * γ) * B ω) ∧
          vecNorm ξ ≤ B ω ∧
          ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
            ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * B ω) := by
  intro W V
  let μ := M.P.toMeasure
  let X := restrictionErrorSum M z i j
  have hqr : 0 < 2 * q := by linarith
  have hXfinite : (∫⁻ ω, X ω ^ (2 * q) ∂μ) ≠ ∞ := by
    intro ht
    have hx := restriction_error_sum_moment_le.trans_lt ENNReal.ofReal_lt_top
    change (∫⁻ ω, X ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) < ∞ at hx
    rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hx
    exact (lt_irrefl ∞) hx
  have hX₀ : ∀ᵐ ω ∂μ, X ω ≠ ∞ := by
    filter_upwards [ae_lt_top' (hXm.pow_const (2 * q)) hXfinite] with ω hω
    intro ht
    change X ω ^ (2 * q) < ∞ at hω
    rw [ht, ENNReal.top_rpow_of_pos hqr] at hω
    exact (lt_irrefl ∞) hω
  let x := fun ω ↦ (X ω).toReal
  let x' := hXm.ennreal_toReal.mk x
  have hxm : Measurable x' := hXm.ennreal_toReal.measurable_mk
  have hxx' : x =ᵐ[μ] x' := hXm.ennreal_toReal.ae_eq_mk
  have hx'₀ : ∀ᵐ ω ∂μ, 0 ≤ x' ω :=
    hxx'.mono fun _ he ↦ he ▸ ENNReal.toReal_nonneg
  obtain ⟨hm, hB⟩ := restrictionWitness_bounds hC hγ hq hij hDm hxm hD hx'₀
  refine ⟨restrictionWitness C γ q j i D x', hm, ?_⟩
  filter_upwards [hB, hxx', hX₀, hD, restriction_estimates] with ω hBω he hfin hDw hest
  obtain ⟨hB₁, hdrift, hslope, hbudget⟩ := hBω
  let K := C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D ω
  let r := (3 : ℝ) ^ (-((j : ℝ) - i) / 4)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  have hx' : ENNReal.ofReal (x' ω) = X ω := by
    rw [← he]
    exact ENNReal.ofReal_toReal hfin
  refine ⟨?_, hB₁, ?_⟩
  · change K * (1 + x' ω / Real.sqrt (q * γ)) = K * (1 + x ω / Real.sqrt (q * γ))
    rw [he]
  intro u g hu
  obtain ⟨hs, hd, hb⟩ := hest u g hu
  refine ⟨hd.trans ?_, ?_, hb.trans ?_⟩
  · change ENNReal.ofReal K * X ω ≤ _
    rw [← hx', ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal hdrift
  · have hs' : ENNReal.ofReal (vecNorm (affineSlope z i u.toFun)) ≤ ENNReal.ofReal K :=
      le_self_add.trans (le_self_add.trans hs)
    exact ((ENNReal.ofReal_le_ofReal_iff hK).1 hs').trans hslope
  · change ENNReal.ofReal K * (ENNReal.ofReal r + X ω) ≤ _
    rw [← hx', ← ENNReal.ofReal_add (by dsimp [r]; positivity)
      (show 0 ≤ x' ω from he ▸ ENNReal.toReal_nonneg), ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal hbudget

end AZCondensed.Maximal
