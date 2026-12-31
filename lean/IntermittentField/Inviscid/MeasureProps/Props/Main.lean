module

public import IntermittentField.Inviscid.MeasureProps.Props.Clause
public import IntermittentField.Inviscid.MeasureProps.Props.Psd
public import IntermittentField.Inviscid.MeasureProps.MeanB.Main

/-!
# Theorem 3.1(d), the clauses that do not need the interior identity

For `γ ≤ γ_A` and every energy measure `μ` of a rotation invariant shell model: `μ_ω(E)` is positive
semidefinite for every Borel `E`, the balls `Q ⊆ D̄` satisfy the second convergence of (e.A.measure) and
`μ(∂Q) = 0` a.s., and the mean is `E μ(D) = (1 + δ) I` with `|δ| ≤ C √γ |log γ|^{7/2}`
(`ivprop_basic_clauses`). The positivity clauses need the interior identity `ξ·(∫χ dμ)ξ = σ₀⁻¹ 𝓘_ξ(χ)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- **Theorem 3.1(d), without the positivity clauses**: the quantifier prefix and the first, second and
last clauses of `isEnergyMeasure_properties`. -/
theorem ivprop_basic_clauses (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
      (∀ (c : Vec d) (r : ℝ), 0 < r → ball c r ⊆ closure (cube 0 0) →
        (∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
          (matrixOperatorNorm ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) •
            (Matrix.of fun a b ↦ ∫ x in ball c r,
              ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
            μ ω (ball c r)) ^ p) ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (ball c r)) = 0) ∧
      ∃ δ : ℝ, |δ| ≤ C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ∧ ∀ a b : Fin d,
        Integrable (fun ω ↦ μ ω (cube 0 0) a b) M.P.toMeasure ∧
        ∫ ω, μ ω (cube 0 0) a b ∂M.P.toMeasure = (1 + δ) * (1 : Mat d) a b := by
  obtain ⟨C, γ₁, hC, hγ₁, hmean⟩ := ivpropB_mean_of_frontier d cstar hc
  obtain ⟨γ₂, hγ₂, hcube⟩ := ivprop_cube_clause d cstar hc
  refine ⟨C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  have h1 := le_min_iff.1 hle
  have hball := hcube γ hγ h1.2 M hM hrot μ hμ
  refine ⟨ivprop_psd M hμ, hball, hmean γ hγ h1.1 M hM hrot μ hμ ?_⟩
  have := (hball 0 (1 / 2) (by norm_num) (by
    rw [← ivmeasA_cube_zero]; exact subset_closure)).2
  rwa [← ivmeasA_cube_zero] at this

end IntermittentField
