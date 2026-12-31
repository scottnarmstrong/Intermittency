module

import IntermittentField.Provider.signedGradient_rate
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.gradMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing

/-! # `signedGradient_rate`

Source: *The intermittent field*, `sections/01-statements.tex:182-185`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(c), (e.A.signed) (`01-statements.tex:182-185`): for `s > γ/2` and `1 ≤ p < ∞` there are
`c > 0` and `C_{s,p}`, depending only on `d, c*, γ, s, p`, such that for `0 < ν ≤ σ̄₀(0)`,
`‖𝟙_D J^ν_0 − 𝟙_D J⁰_0‖_{L^p(ℙ; H^{−s}(ℝ^d))} ≤ C_{s,p} η₀(ν)^c`, `η₀(ν) = ν/σ̄₀(0)`. The norm is
MatrixChaos's `sobolevNegNorm` of the matrix field (componentwise, `01-statements.tex:163`); `σ̄₀(0)` is any
limit `s₀` of `σ̄₀(ν)`. -/
theorem signedGradient_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → ∃ c C : ℝ, 0 < c ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
      ∀ ν : {v : ℝ // 0 < v}, ν.1 ≤ s₀ →
        (∫⁻ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦
            MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
              (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
            signedGradientPairing ω (MatrixChaos.testMatrix Φ)) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (ν.1 / s₀) ^ c) :=
  by exact IntermittentField.Provider.signedGradient_rate d hd cstar hcstar

end

end IntermittentField
