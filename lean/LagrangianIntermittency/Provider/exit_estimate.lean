module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.exitThreshold
import LagrangianIntermittency.ABK5.Package.Carrier
import LagrangianIntermittency.ABK5.Package.P45
import LagrangianIntermittency.Exit.Crossing.Bound
import LagrangianIntermittency.Exit.Threshold.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proof of `LagrangianIntermittency.exit_estimate`: Proposition 4.5 (`01:519–534`, `07:84–127`).
The constants `C_ex, c_ex` are those of the crossing bound `ljcross_exit_bound`; `Creg, CA` and the
tail rate of `Y_i(ε₀)` are those of `liabk5_P45_ingredients`. Clause (a) is
`ljxi_exitThreshold_clauses` and clause (b) is `ljcross_exit_bound`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- `C √γ |log γ| ^ (7/2) ≤ ε` for small `γ`. -/
private theorem exit_estimate_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ, 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      C * Real.sqrt γ * Real.rpow |Real.log γ| (7 / 2) ≤ ε := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 7) (by norm_num)).abs.rpow_const
    (p := 7 / 2) (Or.inr (by norm_num))).const_mul C
  rw [abs_zero, Real.zero_rpow (by norm_num), mul_zero] at h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h.eventually (Iic_mem_nhds hε))
  refine ⟨u, hu, fun γ hγ hle => ?_⟩
  have h1 : C * |Real.log γ * γ ^ (1 / 7 : ℝ)| ^ (7 / 2 : ℝ) ≤ ε := hsub ⟨hγ, hle⟩
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hγ.le _), ← Real.rpow_mul hγ.le,
    show (1 / 7 : ℝ) * (7 / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
  refine le_of_eq_of_le ?_ h1
  change C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) = _
  ring

/-- Proposition 4.5 (`01-statements.tex:521–531`): the statement of `exit_estimate`. -/
theorem exit_estimate (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cex cex : ℝ, 1 ≤ Cex ∧ 0 < cex ∧ cex ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C ε₀ γ₁ Creg CA : ℝ, 1 ≤ C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let Ξ : ℤ → Vec d → (ℤ → ShellField d) → ℝ := fun i z ↦ exitThreshold M Creg CA ε₀ i z
      (∀ (i : ℤ) (z : Vec d),
        (∀ ω, 1 ≤ Ξ i z ω) ∧ AEMeasurable (Ξ i z) M.P.toMeasure ∧
        (∀ z' : Vec d, IdentDistrib (Ξ i z) (Ξ i z') M.P.toMeasure M.P.toMeasure) ∧
        (∀ s : ℝ, 3 ≤ s → M.P.toMeasure {ω | s < Ξ i z ω} ≤
          ENNReal.ofReal (2 * Real.exp (-(s / (C * γ * |Real.log γ| ^ 6))))) ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ * |Real.log γ| ^ 6)⁻¹ →
          ∫⁻ ω, ENNReal.ofReal (Ξ i z ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal ((5 : ℝ) ^ q)) ∧
      ∀ m n : ℤ, n + 2 ≤ m → ∀ i : ℤ, n ≤ i → ∀ z : Vec d,
        ∀ᵐ ω ∂M.P.toMeasure,
          ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
          ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
            Cex * Ξ i z ω * t ≤ (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n →
          ∀ x ∈ closure (cube z (i - 1)),
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
                {p | ContinuousPath.exitTime (cube z i) p ≤ ENNReal.ofReal t} ≤
              ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t)))) := by
  obtain ⟨Cex, cex, hCex, hcex, hcex1, hcross⟩ := Exit.ljcross_exit_bound d hd
  refine ⟨Cex, cex, hCex, hcex, hcex1, fun cstar hcstar => ?_⟩
  obtain ⟨gP, Creg, CA, Cfl, c, hgP, hCreg, hCA, -, hc, hP⟩ :=
    liabk5_P45_ingredients d hd cstar hcstar.1
  obtain ⟨ε₀, g1, hε₀, hε₀4, hg1, hg132, hbound⟩ := hcross cstar hcstar.1 Creg CA hCreg hCA
  obtain ⟨g2, hg2, hsmall⟩ := exit_estimate_small Cfl hε₀
  refine ⟨max 1 (3 / (c * ε₀ ^ 2)), ε₀, min g1 (min gP g2), Creg, CA, le_max_left _ _, hε₀, hε₀4,
    lt_min hg1 (lt_min hgP hg2), (min_le_left _ _).trans hg132, ?_⟩
  intro γ hγ hγ₁ M hM _ Ξ
  obtain ⟨hMγ, hcs⟩ := liabk5_isShellModel hM
  have hγP : M.gamma ≤ gP :=
    hMγ.trans_le (hγ₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hep : ε₀ ∈ Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2))
      (1 / 4) := by
    rw [hMγ]
    exact ⟨hsmall γ hγ.1 (hγ₁.trans ((min_le_right _ _).trans (min_le_right _ _))), hε₀4⟩
  have hY (m : ℤ) := hP M hcs hγP ε₀ hep m
  refine ⟨fun i z => ?_, fun m n hnm i _ z => ?_⟩
  · exact Exit.ljxi_exitThreshold_clauses M hMγ hγ.2 Creg CA ε₀ c _ i hc
      ((div_le_iff₀ (mul_pos hc (pow_pos hε₀ 2))).1 (le_max_right _ _)) (hY i).2.1 z
  · exact hbound γ hγ (hγ₁.trans (min_le_left _ _)) M hMγ hcs m n i (by omega) z (hY i).2.2

end

end LagrangianIntermittency.Provider
