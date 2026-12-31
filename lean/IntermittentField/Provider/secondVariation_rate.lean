module

import IntermittentField.Second.Rate.Main
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell

/-! Proof of `IntermittentField.secondVariation_rate`: `sections/10-second.tex:53-54`, proved in
`IntermittentField.Second.Rate.Main`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(a), (e.F.second) (`01-statements.tex:425-432`): for every `q ∈ [2, ∞)` there are `C` and
`γ_{K,q} > 0` (depending only on `d, c*, K, q`) such that for `0 ≤ k₀ < k₁ < K`, every law with `γ ≤ γ_{K,q}`,
every `ν > 0` (the model's), `m ∈ ℤ` and unit `e`,
`‖δB e − t₀t₁ A₀₁ e‖_{L^q(ℙ; (H^{1/4}(D; ℝ^d))^*)} ≤ C γ^{3/2}`, with `J_i = J^{[k_i]}(·/r_i)`,
`t_i = 3^{γ(m−k_i)}/σ̄_m`. -/
theorem secondVariation_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (K : ℕ) (hK : 2 ≤ K) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q : ℝ, 2 ≤ q → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
      ∀ k₀ k₁ : ℕ, k₀ < k₁ → k₁ < K →
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (e : Vec d), e ⬝ᵥ e = 1 →
        let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let t : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((m : ℝ) - k)) / sigmaBar M m
        let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
          shellResponseGrad (fun x ↦ J k ω x *ᵥ e)
        let A : (ℤ → ShellField d) → Vec d → Vec d := fun ω ↦
          shellResponseGrad (fun x ↦ J k₀ ω x *ᵥ V k₁ ω x + J k₁ ω x *ᵥ V k₀ ω x)
        (∫⁻ ω, MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
            (cube (0 : Vec d) 0).indicator
              (fun y ↦ secondVariation M.nu_pos m k₀ k₁ ω y *ᵥ e - (t k₀ * t k₁) • A ω y)
              (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * γ ^ (3 / 2 : ℝ)) := by
  have _ := hK
  exact sorate_rate d hd cstar hcstar K

end

end IntermittentField.Provider
