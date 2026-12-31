module

import IntermittentField.Provider.tendsto_dissipation_pair
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.bK

/-! # `tendsto_dissipation_pair`

Source: *The intermittent field*, `sections/01-statements.tex:341-359`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.9(b) at `ν > 0` (`μ_e = σ̄_m⁻¹ν|∇u_m[e]|² dx`), under the hypotheses of
Corollary 3.7(a): pair measure, `E ⨍_P (μ_e ⊗ μ_e)(A(P))/|A(P)| → e^{4bλ}`,
`A(P) = {(x, x') ∈ P × P : ¼3^n ≤ |x − x'|_∞ ≤ ¾3^n}`. -/
theorem tendsto_dissipation_pair (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let f : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ω x ↦
      (sigmaBar (M N) (m N))⁻¹ * ((M N).nu * vecNormSq (solutionGrad (cube 0 (m N))
        (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) e 0 x))
    let A : ℕ → (Fin d → ℤ) → Set (Vec d × Vec d) := fun N y ↦
      {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        (∫ z in A N y, f N ω z.1 * f N ω z.2) / (volume (A N y)).toReal) ∂(M N).P.toMeasure)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (4 * MatrixChaos.bK d 1 * lam)))) :=
  by exact IntermittentField.Provider.tendsto_dissipation_pair d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim e he

end

end IntermittentField
