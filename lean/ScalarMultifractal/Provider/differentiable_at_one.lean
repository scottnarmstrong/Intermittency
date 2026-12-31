module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import Mathlib.Analysis.Convex.Deriv
import ScalarMultifractal.Frozen.typical_points
import ScalarMultifractal.One.Diff.Limit.Slopes

/-! # Differentiability at one (Theorem 3.23)

Source: `sections/02-results.tex:313-318`, proof `sections/14b-one.tex:228-593`. Both one-sided slopes of `μ_q` at
`q = 1` are `d - D₀` (`One/Diff/Limit`, Step 9). The exponents and the one-sided slopes are those of
Theorem 3.15. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Theorem 3.23 (differentiability at one), in the form. -/
theorem differentiable_at_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γdiff : ℝ, 0 < γdiff ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdiff →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q) ∧
        ∃ D0 m ξ2 : ℝ,
          (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
            ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              0 < traceMeasure (μ ω) hA (cube 0 0) ∧
              ∀ᵐ x ∂traceMeasure (μ ω) hA, x ∈ closure (cube 0 0) →
                lowerLocalDim (traceMeasure (μ ω) hA) x = D0 ∧
                upperLocalDim (traceMeasure (μ ω) hA) x = D0) ∧
          HasDerivAt (fun q ↦ (d : ℝ) * (q - 1) - (ξe (2 * q) - γ * q)) D0 1 ∧
          HasDerivAt (fun q ↦ ξe (2 * q) - γ * q) m 1 ∧
          HasDerivAt ξe ξ2 2 ∧
          (d : ℝ) - m = D0 ∧ (d : ℝ) + γ - 2 * ξ2 = D0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, _, hγ₁, -, H₁⟩ := typical_points d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := One.Diff.Limit.exists_localDim_eq_slopes d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hξ, hμe, hconv, -, mplus, mminus, hp, hm, -⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  obtain ⟨D0, hD0, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot
  have hpm : mminus ≤ mplus := by
    have h := hconv.leftDeriv_le_rightDeriv_of_mem_interior (x := 1)
      (by rw [interior_Icc]; constructor <;> norm_num)
    rwa [hm.derivWithin (uniqueDiffWithinAt_Iio 1), hp.derivWithin (uniqueDiffWithinAt_Ioi 1)] at h
  obtain ⟨h1, h2⟩ := H₂ _ mplus mminus (fun q hq ↦ (hμe q hq).1) hp hm hpm
  obtain rfl : mminus = mplus := by linarith
  -- the two one-sided derivatives give the derivative
  have hder : HasDerivAt (fun q ↦ ξe (2 * q) - γ * q) mminus 1 := by
    have h := hm.union hp
    rwa [Set.Iio_union_Ioi, Set.compl_eq_univ_sdiff, hasDerivWithinAt_sdiff_singleton, hasDerivWithinAt_univ] at h
  have hξ2 : HasDerivAt ξe ((mminus + γ) / 2) 2 := by
    have h3 : HasDerivAt (fun p : ℝ ↦ p / 2) (1 / 2) 2 := (hasDerivAt_id (2 : ℝ)).div_const 2
    have h5 := (HasDerivAt.comp_of_eq 2 hder h3 (by norm_num)).add (h3.const_mul γ)
    convert h5 using 1
    · ext p
      simp only [Pi.add_apply, Function.comp_apply]
      rw [mul_div_cancel₀ p two_ne_zero]; ring
    · ring
  refine ⟨ξe, hξ, hμe, D0, mminus, (mminus + γ) / 2, hD0, ?_, hder, hξ2, h2, by linarith⟩
  have h6 := (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (d : ℝ)).sub hder
  rw [mul_one, h2] at h6
  exact h6

end

end ScalarMultifractal.Provider
