module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TopObservation
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodSample
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-! # The first observation of the induction over the blocks

Section 11, Step 6f (`12-order.tex:350`): a solution for `a_0` on a cube `y + □_0` of `□_1` with the
affine data `e` is close to `e` on `W_S^+ = □_{-1}`, by the bound of Step 6d for the cube `y + □_0`
as a subcube of `□_1`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.OrderLowerBlock

/-- `|ξ_S - e| + E(u, W_S^+) ≤ C₀ C T² √γ`, for a sample with the bounds of Step 6d on `□_1`. -/
theorem exists_tilted_top (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (M : ABKModel d) (C T ε : ℝ) (L n : ℤ) (ω : ℤ → ShellField d),
      0 ≤ C → C₀ * (C * T ^ 2) * Real.sqrt M.gamma ≤ 1 → n ≤ 1 → SampleBounds M C T ε L n 1 ω →
      ∀ (y : Vec d) (hsub : cube (0 : Vec d) (-1) ⊆ cube y 0), cube y 0 ⊆ cube 0 1 →
      ∀ e : Vec d, vecNorm e = 1 → ∀ u : H1Function (cube y 0),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube y 0) u 0 →
      (∃ w : H10Function (cube y 0), w.toH1Function.toFun =ᵐ[volume.restrict (cube y 0)]
        fun x ↦ u.toFun x - vecDot e x) →
      let hL := u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)
      vecNorm (affineSlope (cube 0 (-1)) (cube_isDomain 0 (-1)) (hL.toLp u.toFun) - e) +
        affineExcessScaled (-1) (cube 0 (-1)) u.toFun ≤ C₀ * (C * T ^ 2) * Real.sqrt M.gamma := by
  obtain ⟨C₁, hC₁, h⟩ := exists_observation_top d hd 1
  refine ⟨3 * C₁, by linarith only [hC₁], ?_⟩
  intro M C T ε L n ω hC hsmall hn hS y hsub hsub' e he u hu hbc hL
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hp : 0 ≤ C * T ^ 2 * Real.sqrt M.gamma := by positivity
  have herr := ((hS 1 hn le_rfl).2.2.1 0 (by norm_num) (by norm_num)).2 y 0 (by norm_num) hsub'
  have h3 : (3 : ℝ) ^ (1 / 128 * (((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ))) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
    norm_num
  have herr' : homogErrorS (1 / 32) 1 y 0 (coeffField M.nu 0 ω) (sigmaBar M 0) ≤
      3 * (C * T ^ 2 * Real.sqrt M.gamma) := by
    have := mul_le_mul_of_nonneg_right h3 hp
    linarith only [herr, this]
  have hone : homogErrorS (1 / 32) 1 y 0 (coeffField M.nu 0 ω) (sigmaBar M 0) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hC₁ hp
    linarith only [herr', hsmall, this]
  refine (h y 0 (-1) (by norm_num) hsub (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain y 0).2.1) M.nu M.nu_pos
    (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) (sigmaBar M 0)
    (Annealed.sigmaBar M 0).2 e he u hu hbc hone).trans ?_
  have := mul_le_mul_of_nonneg_left herr' hC₁0
  linarith only [this]

end QuenchedIntermittency.OrderLowerBlock
