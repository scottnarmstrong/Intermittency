module

import IntermittentField.Provider.centralNinth
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix

/-! # `centralNinth`

Source: *The intermittent field*, `sections/01-statements.tex:213-215, sections/07-inviscid.tex:290-310`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Remark 3.3 (`01-statements.tex:213-215`, proof 07:290-310): for a unit vector `e`, the limit `T_{A_*}e` of
`𝟙_{A_*} J^ν_0 e` in `L^p(ℙ; H^{−s}(ℝ^d))`, `s > γ/2`, exists (first conjunct; every `s > γ/2`, `p ≥ 1`, one limit);
for every such limit, almost surely `T_{A_*}e ∈ H^{−γ/2}(ℝ^d)` iff `u⁰₀[e]` is constant on `A_*`; this event has
probability less than one; and `E ‖T_{A_*}e‖^p_{H^{−s}} = ∞` for `s ≤ γ/2`, `p ≥ 1` (the norm `⊤` off the space).
Vector fields `v` are represented by `v eᵀ` (norm `‖v‖` for `|e| = 1`); "the limit" is quantified as every `T` with
the convergence for some `s > γ/2`, `p ≥ 1` (unique a.s.). A limit is a functional `T`, linear in the test matrix for
every realization, with `ω ↦ ‖𝟙_{A_*} J^ν_0 e eᵀ − T‖_{H^{−s}}` a.e.-measurable (an element of `L^p(ℙ; H^{−s})`), and
`E ‖𝟙_{A_*} J^ν_0 e eᵀ − T‖^p_{H^{−s}} → 0` (`IsLimit`; every quantified functional passed to `sobolevNegNorm` carries
linearity and a.e.-measurability). -/
theorem centralNinth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, vecDot e e = 1 →
      let Lν : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) →
          ℝ := fun ν ω Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) (fun x ↦ Matrix.vecMulVec
          ((cube (0 : Vec d) (-2)).indicator (fun y ↦ gradMatrix ν.2 0 ω y *ᵥ e) (WithLp.ofLp x)) e)
      let IsLimit : ((ℤ → ShellField d) →
          (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) →
          ℝ) → ℝ → ℝ → Prop := fun T s p ↦
        (∀ ω, IsLinearMap ℝ (T ω)) ∧
        (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
          MatrixChaos.sobolevNegNorm s (fun Φ ↦ Lν ν ω Φ - T ω Φ)) M.P.toMeasure) ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
            MatrixChaos.sobolevNegNorm s (fun Φ ↦ Lν ν ω Φ - T ω Φ) ^ p ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)
      (∃ T, ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → IsLimit T s p) ∧
      ∀ T, (∃ s p : ℝ, γ / 2 < s ∧ 1 ≤ p ∧ IsLimit T s p) →
        (∀ᵐ ω ∂M.P.toMeasure, MatrixChaos.sobolevNegNorm (γ / 2) (T ω) < ⊤ ↔
          ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a) ∧
        M.P.toMeasure {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a} < 1 ∧
        ∀ s : ℝ, s ≤ γ / 2 → ∀ p : ℝ, 1 ≤ p →
          ∫⁻ ω, MatrixChaos.sobolevNegNorm s (T ω) ^ p ∂M.P.toMeasure = ⊤ :=
  by exact IntermittentField.Provider.centralNinth d hd cstar hcstar

end

end IntermittentField
