module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AnomalousScaling.Prelim.HomogModel.ResponseTail
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import Algsuperdiff.Section3.Provider.Tail.TailSqrt
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentSplitter

/-! # Moments of the response at a lower cutoff

The one-cube moment bound used in the proof of AZ's Lemma `l.root.moments`
(`sections/07-root.tex:253–255`).
-/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The subexponential term governs the moments of the coarse response at cutoffs
at least `Chom * |log ε|` scales below the observation cube. -/
theorem rootCoarseJ_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C A Chom γ₀ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 8 ≤ Chom ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (l L : ℤ) (ε : ℝ), ε ∈ Set.Ioc 0 (1 / 2) → γ ≤ ε / A →
          (L : ℝ) ≤ (l : ℝ) - Chom * |Real.log ε| →
          ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (q : ℝ),
            1 ≤ q → q ≤ γ⁻¹ →
              ∫⁻ ω, ENNReal.ofReal (coarseJ (rotCube R x l) (coeffField M.nu L ω).toFun
                (Annealed.sigmaBar M L)) ^ q ∂M.P.toMeasure ≤
                ENNReal.ofReal (C * q * ε * γ) ^ q := by
  obtain ⟨A, Chom, γ₀, hA, hChom, hγ₀, htail⟩ :=
    Prelim.homog_coarseJ_sup_tail d cstar hcstar
  let C := 1 + gammaMomentConst 1 * A + gammaMomentConst (1 / 4) * A * (24 * A ^ 4)
  have hC : 1 ≤ C := by
    have := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1)).le
    have := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 4)).le
    dsimp only [C]
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, A, Chom, γ₀, hC, hA, hChom, hγ₀,
    fun γ M hM hrot hg l L ε hε hγε hL R hR x q hq hqγ ↦ ?_⟩
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hε0 := hε.1
  have h₁ : 0 < A * ε * γ := by positivity
  have h₂ : 0 < A * ε * Real.exp (-1 / (A * γ)) := by positivity
  obtain ⟨Y, Z, hYm, hZm, hdom, hY, hZ⟩ := htail γ M hM hrot hg l ε hε hγε R hR x
  let X : Cutoff.ShellSeq d → ℝ := fun ω ↦ max (Y ω) 0 + max (Z ω) 0
  have hX : ∀ ω, 0 ≤ X ω := fun ω ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)
  have htwo : Probability.IsTwoTermBigOWith M.P.toMeasure (gammaSigma 1) (gammaSigma (1 / 4))
      X (A * ε * γ) (A * ε * Real.exp (-1 / (A * γ))) :=
    ⟨fun ω ↦ max (Y ω) 0, fun ω ↦ max (Z ω) 0,
      Probability.isAdmissibleTail_gammaSigma one_pos,
      Probability.isAdmissibleTail_gammaSigma (by norm_num), h₁, h₂,
      (hYm.max measurable_const).add (hZm.max measurable_const),
      hYm.max measurable_const, hZm.max measurable_const, fun _ ↦ le_rfl,
      by simpa only [max_comm] using Provider.Tail.isBigOWith_max_zero h₁ hY,
      by simpa only [max_comm] using Provider.Tail.isBigOWith_max_zero h₂ hZ⟩
  refine lintegral_rpow_le_of_twoTerm_of_ae_le one_pos (by norm_num) hq hX htwo ?_ ?_
  · filter_upwards [hdom] with ω hω
    exact ENNReal.ofReal_le_ofReal ((hω L hL).trans (add_le_add (le_max_left ..) (le_max_left ..)))
  · have hexp := Prelim.homog_exp_neg_inv_le (inv_pos.mpr hA0) hγ 4
    have hpow : q ^ (3 : ℕ) * Real.exp (-1 / (A * γ)) ≤ (24 * A ^ 4) * γ := by
      rw [show -1 / (A * γ) = -(A⁻¹ * γ⁻¹) by rw [neg_div, one_div, mul_inv]]
      calc
        _ ≤ γ⁻¹ ^ (3 : ℕ) * Real.exp (-(A⁻¹ * γ⁻¹)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hq]) hqγ _)
            (Real.exp_pos _).le
        _ ≤ γ⁻¹ ^ (3 : ℕ) * ((4 : ℕ).factorial * ((A⁻¹)⁻¹ * γ) ^ (4 : ℕ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by norm_num; field_simp
    have hrare := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ gammaMomentConst (1 / 4) * A * ε * q by
        have := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 4)).le
        positivity)
    norm_num [Real.rpow_natCast]
    dsimp only [C]
    calc
      _ = gammaMomentConst 1 * A * (q * ε * γ) +
          (gammaMomentConst (1 / 4) * A * ε * q) * (q ^ (3 : ℕ) * Real.exp (-1 / (A * γ))) := by
        ring
      _ ≤ gammaMomentConst 1 * A * (q * ε * γ) +
          (gammaMomentConst (1 / 4) * A * ε * q) * ((24 * A ^ 4) * γ) :=
        add_le_add_right hrare _
      _ ≤ _ := by
        have h : 0 ≤ q * ε * γ := by positivity
        linarith only [h, show
          gammaMomentConst 1 * A * (q * ε * γ) +
            (gammaMomentConst (1 / 4) * A * ε * q) * ((24 * A ^ 4) * γ) + q * ε * γ =
          (1 + gammaMomentConst 1 * A + gammaMomentConst (1 / 4) * A * (24 * A ^ 4)) *
            q * ε * γ by ring]

end AnomalousScaling.Root
