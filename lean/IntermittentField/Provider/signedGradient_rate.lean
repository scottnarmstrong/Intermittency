module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
import IntermittentField.Signed.Rate.Main
import MatrixChaos.Common.Sobolev.Basic.Dual

/-! Proof of the theorem `IntermittentField.signedGradient_rate` (`sections/01-statements.tex:182-185`; proof
`sections/07-inviscid.tex:155-172`). `sgrate_lt_one` proves it for `s < 1`, with `c = κ'θ/p`; for larger `s`
the norm is smaller (`sobolevNegNorm_mono`), 07:172: apply the case `s' = min{s, (2+γ)/4} < 1`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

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
          ENNReal.ofReal (C * (ν.1 / s₀) ^ c) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hγA1, h⟩ := sgrate_lt_one d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle s hs p hp ↦ ?_⟩
  have hγ1 : γ ≤ 1 / 2 := hle.trans hγA1
  have hs'0 : γ / 2 < min s ((2 + γ) / 4) := lt_min hs (by linarith)
  have hs'1 : min s ((2 + γ) / 4) < 1 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c, C, hc, hM⟩ := h γ hγ hle _ hs'0 hs'1 p hp
  refine ⟨c, C, hc, fun M hM' hrot s₀ hs₀ ν hνs ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
    (MatrixChaos.sobolevNegNorm_mono (min_le_left _ _) _) hp0.le) (by positivity))
    (hM M hM' hrot s₀ hs₀ ν hνs)

end

end IntermittentField.Provider
