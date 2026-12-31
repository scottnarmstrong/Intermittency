module

import IntermittentField.Second.Rate.Limit
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell

/-! # Proof of `tendsto_secondVariation`

`sections/10-second.tex:20` and Step 4 (`10:55-56`); the proof is `sorate_limit`. The fixed law of `𝐣₀` is not
used: the shell sizes have moments bounded uniformly in `γ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(a), second sentence (`01-statements.tex:433-434`): if the law of `j_0` is fixed (`μ₀`) and
`ϱ_m → ρ₀ ∈ [0, ∞)` as `γ → 0` (along models `M N` with `γ_N → 0`; `ν` and `m` may vary with `N`), then
`γ⁻¹ δB e → c₀² A₀₁ e` in `L^q(ℙ; (H^{1/4}(D; ℝ^d))^*)` for every `q ∈ [2, ∞)`, `c₀ = (c*(1 + ρ₀))^{−1/2}`.
The binders `K`, `2 ≤ K`, `k₁ < K` of the source are dropped (they constrain nothing here: take `K = k₁ + 1`);
the convergence is that of 10:56 ("the two fields are functions of the same shells, and their difference tends
to zero"). -/
theorem tendsto_secondVariation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (ShellField d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N))
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (M N).nu (γ N) cstar (m N)) atTop (𝓝 ρ₀))
    (e : Vec d) (he : e ⬝ᵥ e = 1) (q : ℝ) (hq : 2 ≤ q) :
    haveI : NeZero d := ⟨by omega⟩
    let J : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellResponseGrad (fun x ↦ J N k ω x *ᵥ e)
    let A : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      shellResponseGrad (fun x ↦ J N k₀ ω x *ᵥ V N k₁ ω x + J N k₁ ω x *ᵥ V N k₀ ω x)
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    Tendsto (fun N ↦ ∫⁻ ω, MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
        (cube (0 : Vec d) 0).indicator
          (fun y ↦ (γ N)⁻¹ • (secondVariation (M N).nu_pos (m N) k₀ k₁ ω y *ᵥ e) -
            c₀ ^ 2 • A N ω y)
          (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e)) ^ q ∂(M N).P.toMeasure)
      atTop (𝓝 0) :=
  by
  have _ := hlaw
  exact sorate_limit d hd cstar hcstar k₀ k₁ hk γ hγ hγ0 M hM hRot m ρ₀ hρ₀ hϱ e he q hq

end

end IntermittentField.Provider
