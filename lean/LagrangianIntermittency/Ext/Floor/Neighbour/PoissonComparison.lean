module

public import LagrangianIntermittency.ABK5.Package.Carrier
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Poisson comparison on good cubes

The sum of the two derivative gauges dominates the normalized maximum
in ABK26 Proposition 5.1. The conclusion is in the scale normalization
of `e.floor.poisson` in `sections/06-floor.tex:119–125`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

/-- The good-cube Poisson comparison under an upper bound on the sum of
shell charges. The charge can be any shellwise majorant of the sum of
the two derivative gauges in `e.floor.good`. -/
theorem floor_poisson_of_charge_majorant (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (Cgood : ℝ) (hCgood : 0 < Cgood) :
    ∃ γLocal a₀ C : ℝ, 0 < γLocal ∧ γLocal ≤ 1 / 32 ∧ 0 < a₀ ∧ 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γLocal →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    ∀ (i : ℤ) (z : Vec d) (ω : Cutoff.CutoffSample d), ω ∈ goodCubeEvent M Cgood i z δ →
    ∀ charge : {j : ℤ // i ≤ j} → ℝ,
      (∀ j, (3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) *
        (localCubeSecondDerivNorm i (ShellField.translate z (ω.1 j.1)) +
          (3 : ℝ) ^ (-i) * localCubeDerivNorm i (ShellField.translate z (ω.1 j.1))) ≤ charge j) →
      (∑' j, ENNReal.ofReal (charge j)) ≤ ENNReal.ofReal (a₀ * δ * (Real.sqrt M.gamma)⁻¹) →
    ∀ m : ℤ, i ≤ m → ∀ g : Vec d → Vec d,
    ∀ u v : H1Function (cubeSetAt z i),
      IsDirichletSolutionAt (coeffField M.nu m ω.1) z i u g →
      IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M i : ℝ) • (1 : Mat d)) z i v g →
      eLpNorm (fun x => u.toFun x - v.toFun x) ⊤ (volume.restrict (cubeSetAt z i)) ≤
        ENNReal.ofReal (C * δ * (Annealed.sigmaBar M i : ℝ)⁻¹ *
          (3 : ℝ) ^ (3 * (i : ℝ) / 2)) * holderSeminormOn (cubeSetAt z i) (1 / 2) g := by
  obtain ⟨γ₀, C, hγ₀, hC, hABK⟩ :=
    Algsuperdiff.Frozen.Section5.injection_in_L_infty_v2 d cstar hcstar Cgood hCgood
  refine ⟨min γ₀ (1 / 32), C⁻¹, C, lt_min hγ₀ (by norm_num), min_le_right _ _,
    inv_pos.mpr hC, hC, ?_⟩
  intro γ _ hγ M hM δ hδ i z ω hgood charge hcharge hsum m him g u v hu hv
  obtain ⟨hMγ, hMcs⟩ := liabk5_isShellModel hM
  have hlarge : ω ∈ largeScaleEvent M i z (C⁻¹ * δ * (Real.sqrt M.gamma)⁻¹) := by
    rw [mem_largeScaleEvent_iff, largeScaleEventBase, Set.mem_ofPred_eq]
    refine le_trans (ENNReal.tsum_le_tsum ?_) hsum
    intro j
    rw [Cutoff.translateCutoffSample_val, ShellField.translateSequence_apply,
      Algsuperdiff.Section4.Support.shellW1InfGradNorm_def]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)) (hcharge j)
    exact max_le (le_add_of_nonneg_right (mul_nonneg (zpow_nonneg (by norm_num) _)
      (localCubeDerivNorm_nonneg _ _))) (le_add_of_nonneg_left (localCubeSecondDerivNorm_nonneg _ _))
  have hu' := (liabk5_isDirichletSolutionAt_coeffField M m ω z i u g).1 hu
  have h := (hABK M hMcs (hMγ ▸ hγ.trans (min_le_left _ _)) δ hδ i z g ω
    ⟨hgood, hlarge⟩ m him u v hu' hv).1
  let σ : ℝ := Annealed.sigmaBar M i
  have hσ : 0 < σ := Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M i
  have hs : 0 < σ * (3 : ℝ) ^ (-(i : ℝ)) := mul_pos hσ (Real.rpow_pos_of_pos (by norm_num) _)
  have he : σ * (3 : ℝ) ^ (-(i : ℝ)) *
      (C * δ * σ⁻¹ * (3 : ℝ) ^ (3 * (i : ℝ) / 2)) =
        C * δ * (3 : ℝ) ^ ((i : ℝ) / 2) := by
    rw [show σ * (3 : ℝ) ^ (-(i : ℝ)) * (C * δ * σ⁻¹ * (3 : ℝ) ^ (3 * (i : ℝ) / 2)) =
        (σ * σ⁻¹) * (C * δ) * ((3 : ℝ) ^ (-(i : ℝ)) * (3 : ℝ) ^ (3 * (i : ℝ) / 2)) by ring,
      mul_inv_cancel₀ hσ.ne', one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 2
    ring
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (σ * (3 : ℝ) ^ (-(i : ℝ))))
    (by simpa only [Ne, ENNReal.ofReal_eq_zero, not_le] using hs) ENNReal.ofReal_ne_top).1
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hs.le, he]

end LagrangianIntermittency
