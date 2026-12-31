module

import IntermittentField.Provider.tendsto_dissipation_pair_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.bK
public import IntermittentField.Frozen.Defs.IsEnergyMeasure

/-! # `tendsto_dissipation_pair_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:341-359`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.9(b) at `ν = 0` (`μ_e = e·M_{γ,m}e`), under the hypotheses of Corollary 3.7(a):
pair measure, `E ⨍_P (μ_e ⊗ μ_e)(A(P))/|A(P)| → e^{4bλ}`,
`A(P) = {(x, x') ∈ P × P : ¼3^n ≤ |x − x'|_∞ ≤ ¾3^n}`. `μ_e` is the signed measure `e·M_{γ,m}e`
(`E ↦ e·M_{γ,m}(E)e = tr(M_{γ,m}(E) e eᵗ)`), taken through its total variation, which is `μ_e`
itself since `M_{γ,m} ≥ 0` almost surely. -/
theorem tendsto_dissipation_pair_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    let μe : ℕ → (ℤ → ShellField d) → Measure (Vec d) := fun N ω ↦
      SignedMeasure.totalVariation ((Mγ N ω).mapRange
        ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
          (AddMonoidHom.mulRight (Matrix.vecMulVec e e)))
        (continuous_id.mul continuous_const).matrix_trace)
    let A : ℕ → (Fin d → ℤ) → Set (Vec d × Vec d) := fun N y ↦
      {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        ((μe N ω).prod (μe N ω) (A N y)).toReal / (volume (A N y)).toReal) ∂(M N).P.toMeasure)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (4 * MatrixChaos.bK d 1 * lam)))) :=
  by exact IntermittentField.Provider.tendsto_dissipation_pair_inviscid d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn Mγ hMγ lam hlam hlim e he

end

end IntermittentField
