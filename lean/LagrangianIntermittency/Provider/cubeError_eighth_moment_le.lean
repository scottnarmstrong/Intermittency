module

public import IntermittentField.Frozen.Defs.cubeError
import IntermittentField.Frozen.cubeError_moment_le

/-! Proof of `LagrangianIntermittency.cubeError_eighth_moment_le` (Lemma 4.1(d), `01-statements.tex:470`): the
*intermittent field* moment bound (`cubeError_moment_le`, index `1/32`, `κ = 3/4`) and monotonicity of the
error in the index (`homogErrorS_antitone`) give index `1/8`; measurability is that of
`measurable_rootAdjustedError`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem cubeError_eighth_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (z : Vec d) (k : ℤ), k ≤ m → ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
      AEMeasurable (fun ω ↦ cubeError M m z k (1 / 8) ω) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ cubeError M m z k (1 / 8) ω) (ENNReal.ofReal r) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (r * γ)) := by
  obtain ⟨C, c₀, γ₀, hC, hc₀, hγ₀, h⟩ :=
    cubeError_moment_le d hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩
  refine ⟨C, min 1 (min c₀ γ₀), hC, lt_min one_pos (lt_min hc₀ hγ₀), min_le_left _ _,
    fun γ hγ hγc M hM hrot m z k hkm r hr hrc ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hmeas : Measurable fun ω ↦ cubeError M m z k (1 / 8) ω :=
    Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) z k m (by norm_num)
      (Annealed.sigmaBar M k).2
  refine ⟨hmeas.aemeasurable, (eLpNorm_mono hmeas.aestronglyMeasurable fun ω ↦ ?_).trans (h γ hγ
    (hγc.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM hrot m z k hkm r hr
    (hrc.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      hγ.le)))⟩
  have h0 : 0 ≤ cubeError M m z k (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
  have h1 : cubeError M m z k (1 / 8) ω ≤ cubeError M m z k (1 / 32) ω :=
    homogErrorS_antitone (by norm_num) (by norm_num) ..
  simpa only [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)] using h1

end

end LagrangianIntermittency.Provider
