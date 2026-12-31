module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
import LagrangianIntermittency.Peclet.Holder.Main

/-! # The random Hölder scale at `α = 1/2` (`sections/05-peclet.tex:121-123`)

`liholder_main` at `α = 1/2`: the cutoff depth `X_y` of SS at the scale `j` is measurable, has
`E[e^{λX}] ≤ (1 + C_reg) e^{λ (C_reg + 2)}` for `λ ≤ (8 C_reg γ)⁻¹`, and for almost every sample every
`u_m[ξ]` with `y + □_j ⊆ □_m` is Hölder-½ on `y + □_{j-1}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

/-- The scale `X_y` of the Hölder estimate at `α = 1/2` and scale `j`, with its exponential moments and
the pathwise bound. -/
theorem lipeu_scale (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS ≤ 1 / 4 ∧
    ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ j : ℤ,
      ∃ X : Vec d → (ℤ → ShellField d) → ℝ, (∀ y, Measurable (X y)) ∧
        (∀ y (lam : ℝ), 0 ≤ lam → lam ≤ (8 * Creg * γ)⁻¹ →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X y ω)) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((1 + Creg) * Real.exp (lam * (Creg + 2)))) ∧
        ∀ (y : Vec d) (m : ℤ), j ≤ m → cube y j ⊆ cube (0 : Vec d) m →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ∃ v : Vec d → ℝ,
            ContinuousOn v (cube y (j - 1)) ∧
            v =ᵐ[volume.restrict (cube y (j - 1))] (TwoLevel.solutionFun (cube 0 m)
              (cube_isDomain 0 m) (coeffField M.nu m ω)
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) ∧
            ∀ x ∈ cube y (j - 1), ∀ w ∈ cube y (j - 1),
              |v x - v w| ≤ Creg * (3 : ℝ) ^ ((1 - 1 / 2) * X y ω / 2) *
                ((3 : ℝ) ^ ((1 - 1 / 2) * (j : ℝ)) * cubeOscillation (cube y j) j
                  (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
                    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) *
                vecNorm (x - w) ^ (1 / 2 : ℝ) := by
  obtain ⟨kC, C1, Creg, γSS, -, -, hCreg, hγSS, hγ32, hcap, hmain⟩ := liholder_main d cstar hc
  refine ⟨Creg, γSS, hCreg, hγSS, hγ32, hcap, fun γ hγ M hM j ↦ ?_⟩
  have hα1 : (1 / 2 : ℝ) ≤ 1 - Creg * Real.sqrt γ := by
    have h1 : Creg * Real.sqrt γ ≤ Creg * Real.sqrt γSS :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) (by linarith)
    linarith
  obtain ⟨hmeas, -, -, hpath, hexp⟩ := hmain γ hγ M hM j (1 / 2) (by norm_num) hα1
  refine ⟨_, fun y ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hmeas y),
    fun y lam h0 hl ↦ (hexp rfl y lam h0 hl).trans ?_, fun y m hjm hsub ↦ ?_⟩
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
    have : ((⌈Creg⌉₊ + 1 : ℕ) : ℝ) ≤ Creg + 2 := by
      push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ Creg by linarith)]
    exact mul_le_mul_of_nonneg_left this h0
  · filter_upwards [hpath y m hjm hsub] with ω hω ξ
    obtain ⟨v, hvc, hvu, hv⟩ := hω ξ
    exact ⟨v, hvc, hvu, fun x hx w hw ↦ (hv x hx w hw).2⟩

end LagrangianIntermittency
