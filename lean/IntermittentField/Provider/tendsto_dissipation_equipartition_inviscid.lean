module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Zero.Dissipation.Equi

/-! Proof of `IntermittentField.tendsto_dissipation_equipartition_inviscid`: the statement is proved
in `IntermittentField.Zero.Dissipation.Equi` (`zdiss_equi`), from
`tendsto_dissipation_equipartition` and the comparison sequence of viscosities. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Corollary 3.9(a) at `ν = 0`, under the hypotheses of Corollary 3.7(a): equipartition
(`e.dissipation.equi`), with `𝕐_Q = |Q|⁻¹ M_{γ,m}(Q)` (Definition 3.2). (`e.dissipation.rs`) is a
`ν > 0` statement and has no `ν = 0` part. -/
theorem tendsto_dissipation_equipartition_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫ ω, vecDot e (matVecMul (((volume (cube (0 : Vec d) (m N - 2))).toReal)⁻¹ •
      Mγ N ω (cube 0 (m N - 2)))
      e)
      ∂(M N).P.toMeasure) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        |vecDot e (matVecMul (((volume (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))) e) -
          Real.exp (-lam) * Book.Ch02.vecNorm (matVecMul
            (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) e) ^ 2|) ∂(M N).P.toMeasure)
      atTop (𝓝 0) := by
  exact IntermittentField.zdiss_equi d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn Mγ hMγ lam hlam hlim e he

end

end IntermittentField.Provider
