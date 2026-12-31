module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import LagrangianIntermittency.Peclet.Stream.Defs
import LagrangianIntermittency.Peclet.Upper.Local
import LagrangianIntermittency.Peclet.Upper.Pathwise
import LagrangianIntermittency.Peclet.Upper.Scale
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# The pathwise deep bound (Theorem 3.13, Step 4, `(e.pe.deep)` before Hölder)

For almost every `ω`, every `ξ`, and every cube `z + □_l ⊆ z + □_{l+1} ⊆ c + □_{j-1}` with
`c + □_j ⊆ □_m`,
`|∇u_m[ξ]| ≤ C e^{C'/γ} 3^{(j-l)/2} (1+θ_z)^{1+d/γ} 3^{X_c/4} 𝔬_c(ξ)` on `z + □_l`, where
`𝔬_c(ξ) = 3^{-j}‖u - (u)‖_{L̲²(c+□_j)}` and `X_c` is the Hölder cutoff depth of SS
(`liholder_main`, `α = 1/2`), whose exponential moments are bounded.
-/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace LagrangianIntermittency

theorem lipeu_deep (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Cd Cl Creg γSS : ℝ, 0 < Cd ∧ 0 < Cl ∧ 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧
      Creg * Real.sqrt γSS ≤ 1 / 4 ∧
      ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ j : ℤ,
        ∃ X : Vec d → (ℤ → ShellField d) → ℝ, (∀ y, Measurable (X y)) ∧
          (∀ y (lam : ℝ), 0 ≤ lam → lam ≤ (8 * Creg * γ)⁻¹ →
            ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X y ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal ((1 + Creg) * Real.exp (lam * (Creg + 2)))) ∧
          ∀ (m l : ℤ) (c z : Vec d), j ≤ m → cube c j ⊆ cube (0 : Vec d) m →
            cube z (l + 1) ⊆ cube c (j - 1) → ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
              streamTheta M l m z ω ≠ ⊤ →
              ∀ᵐ x ∂volume.restrict (cube z l),
                vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
                  (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x) ≤
                Cd * Real.exp (Cl / γ) * (3 : ℝ) ^ (((j : ℝ) - l) / 2) *
                  (1 + (streamTheta M l m z ω).toReal) ^ (1 + (d : ℝ) / γ) *
                  (3 : ℝ) ^ (X c ω / 4) *
                  cubeOscillation (cube c j) j (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
                    (coeffField M.nu m ω)
                    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) := by
  obtain ⟨Creg, γSS, hCreg, hγSS, hγ32, hcap, hscale⟩ := lipeu_scale d cstar hc
  obtain ⟨Cl0, hCl0, hloc⟩ := lipeu_local d
  have hCreg0 : 0 < Creg := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨Cl0 * Creg * Real.sqrt 3 * (d : ℝ) ^ (1 / 4 : ℝ), 2 * Cl0, Creg, γSS, by positivity,
    by positivity, hCreg, hγSS, hγ32, hcap, fun γ hγ M hM j ↦ ?_⟩
  obtain ⟨X, hXm, hXe, hXp⟩ := hscale γ hγ M hM j
  refine ⟨X, hXm, hXe, fun m l c z hjm hc hW ↦ ?_⟩
  have hg : M.gamma = γ := hM.1
  have hsubm : cube z (l + 1) ⊆ cube (0 : Vec d) m :=
    hW.trans ((compare_cube_mono c (show j - 1 ≤ j by omega)).trans hc)
  filter_upwards [hXp c m hjm hc] with ω hω ξ hθ
  obtain ⟨v, hvc, hvu, hv⟩ := hω ξ
  have hloc' := hloc M m l z ω ξ (by rw [hg]; linarith) hsubm hθ
  rw [hg] at hloc'
  set osc := cubeOscillation (cube c j) j (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)
    with hosc_def
  have hosc : 0 ≤ osc := by
    rw [hosc_def, cubeOscillation, normalizedL2On]; positivity
  set K : ℝ := Creg * (3 : ℝ) ^ ((1 - 1 / 2) * (X c ω : ℝ) / 2) *
    ((3 : ℝ) ^ ((1 - 1 / 2) * (j : ℝ)) * osc) with hKdef
  have hK : 0 ≤ K := by positivity
  have hN := lipeu_normalizedL2_holder hK hW hvc hvu hv
  filter_upwards [hloc'] with x hx
  refine hx.trans ?_
  have E1 : (3 : ℝ) ^ ((1 - 1 / 2) * (X c ω : ℝ) / 2) = (3 : ℝ) ^ ((X c ω : ℝ) / 4) := by
    congr 1; ring
  have E2 : (Real.sqrt d * (3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ) =
      (d : ℝ) ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hd0.le]
    norm_num
  have E3 : (3 : ℝ) ^ (-l) * (3 : ℝ) ^ ((1 - 1 / 2) * (j : ℝ)) * ((3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ) =
      Real.sqrt 3 * (3 : ℝ) ^ (((j : ℝ) - l) / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hmono : Cl0 * Real.exp (2 * Cl0 / γ) * (1 + (streamTheta M l m z ω).toReal) ^
      (1 + (d : ℝ) / γ) * (3 : ℝ) ^ (-l) * normalizedL2On (cube z (l + 1)) (fun y ↦
        TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 y -
        volumeAverage (cube z (l + 1)) (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
          (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
            (cube_isDomain 0 m).2.1) ξ 0)) ≤
      Cl0 * Real.exp (2 * Cl0 / γ) * (1 + (streamTheta M l m z ω).toReal) ^
      (1 + (d : ℝ) / γ) * (3 : ℝ) ^ (-l) * (K * (Real.sqrt d * (3 : ℝ) ^ (l + 1)) ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  refine hmono.trans (le_of_eq ?_)
  rw [E2, hKdef, E1]
  linear_combination (Cl0 * Real.exp (2 * Cl0 / γ) * (1 + (streamTheta M l m z ω).toReal) ^
    (1 + (d : ℝ) / γ) * Creg * (3 : ℝ) ^ ((X c ω : ℝ) / 4) * osc * (d : ℝ) ^ (1 / 4 : ℝ)) * E3

end LagrangianIntermittency
