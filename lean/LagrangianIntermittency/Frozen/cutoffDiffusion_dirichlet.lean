module

import LagrangianIntermittency.Provider.cutoffDiffusion_dirichlet
public import AnomalousScaling.Frozen.Defs.coeffField
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.stoppedTime

/-! # `cutoffDiffusion_dirichlet`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:505`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

open scoped Classical in
/-- Proposition 4.4(b) (`01-statements.tex:505`): for a bounded open cube `U = R(openCube z r)`,
`f ∈ C_b(U)`, `g ∈ C^∞(ℝ^d)` and `w ∈ g + H¹₀(U)` solving `−∇·a_m∇w = f` in `U`, `w` has a
representative `W` continuous on `Ū` with boundary values `g`; for every `x ∈ U`, `𝔼^x_ω[T(U)] < ∞`
and `W(X_{t∧T(U)}) + ∫_0^{t∧T(U)} f(X_s) ds` is a martingale under `𝖯^x_ω`. The same holds for `−ω`
and `a_mᵗ`. -/
theorem cutoffDiffusion_dirichlet (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    let U : Set (Vec d) := matVecMul R '' openCube z r
    let P : (ℤ → ShellField d) → (Vec d → Mat d) → Prop := fun ω' a ↦
      ∀ (f : U →ᵇ ℝ) (g : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ w : H1Function U,
        (∃ v : H10Function U, ∀ᵐ x ∂volume.restrict U, w.toFun x = g x + v.toH1Function.toFun x) →
        IsScalarForcedWeakSolution a U (fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ else 0) w →
        ∃ W : Vec d → ℝ, ContinuousOn W (closure U) ∧ (∀ x ∈ frontier U, W x = g x) ∧
          (∀ᵐ x ∂volume.restrict U, W x = w.toFun x) ∧
          ∀ x ∈ U,
            (∫⁻ p, ContinuousPath.exitTime U p
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure) < ⊤ ∧
            Martingale (fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) ↦
                W (p (stoppedTime U t p)) +
                  ∫ s in Set.Ico (0 : ℝ) (stoppedTime U t p),
                    (if hs : p s.toNNReal ∈ U then f ⟨p s.toNNReal, hs⟩ else 0))
              ContinuousPath.canonicalFiltration
              (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
    P ω (coeffField M.nu m ω).toFun ∧
      P (ShellField.negateSequence ω) (fun x ↦ ((coeffField M.nu m ω).toFun x).transpose) :=
  by exact LagrangianIntermittency.Provider.cutoffDiffusion_dirichlet hd hγ M m hω hR z hr

end

end LagrangianIntermittency
