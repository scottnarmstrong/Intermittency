module

import IntermittentField.Provider.energyMeasure_duchonRobert
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Frozen.Defs.sobolevPairing

/-! # `energyMeasure_duchonRobert`

Source: *The intermittent field*, `sections/01-statements.tex:192-204, sections/07-inviscid.tex:186-195`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(d), (e.A.DR) (`01-statements.tex:192-204`, `07:191-195`): almost surely, for every `χ ∈ C_c^∞(D)` and
all `a, b`,
`σ̄₀(0) (∫ χ dM_γ)_{ab} = −½(⟨j_a, u_b∇χ⟩ + ⟨j_b, u_a∇χ⟩)
  = lim_{ε↓0} ½ ∫_D χ ([S_ε, k_0]∇u_a · ∇S_ε u_b + [S_ε, k_0]∇u_b · ∇S_ε u_a) dx`,
with `u_a = u⁰₀[e_a]`, `k_0` the shell field of cutoff `0` (AZ's `coeffField 0 0`, which is `k_0`),
`⟨j_a, ψ⟩ = ⟨𝟙_D J⁰₀ e_a, k_0ᵗ ψ⟩` (07:195) the `H^{−s₀}`–`H^{s₀}` pairing, `s₀ = 3γ/4`, of `𝟙_D J⁰₀`
with the matrix field whose column `a` is `k_0ᵗψ` (and which vanishes elsewhere), and
`S_ε(k_0∇u_a)(x) = (⟨j_a, ρ_ε(x − ·) e_l⟩)_l`, `ρ_ε = ε^{−d} ρ(·/ε)`. The pairings exist: those with
`u_b∇χ` (first conjunct) and, for small `ε` and `x ∈ supp χ`, those defining `S_ε(k_0∇u_c)(x)` (second
conjunct). `M_γ` is any energy measure, `σ̄₀(0)` any limit `σ₀` of `σ̄₀(ν)`; the statement holds for every mollifier
`ρ` as in the source (even, nonnegative, smooth, integral one, supported in the Euclidean unit ball). -/
theorem energyMeasure_duchonRobert (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ σ₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ρ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → (∀ x, ρ (-x) = ρ x) →
        (∀ x, 0 ≤ ρ x) → ∫ x, ρ x = 1 → tsupport ρ ⊆ Metric.ball 0 1 →
      ∀ᵐ ω ∂M.P.toMeasure,
        let L := fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ)
        let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a x ↦
          inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x)
        let k : EuclideanSpace ℝ (Fin d) → Mat d := fun x ↦
          (coeffField 0 0 ω : CoeffField d) (WithLp.ofLp x)
        let g : Fin d → (EuclideanSpace ℝ (Fin d) → Vec d) → EuclideanSpace ℝ (Fin d) → Mat d :=
          fun a ψ x ↦ Matrix.of fun l c ↦ if c = a then ((k x).transpose *ᵥ ψ x) l else 0
        let j : Fin d → (EuclideanSpace ℝ (Fin d) → Vec d) → ℝ := fun a ψ ↦
          sobolevPairing (3 / 4 * γ) L (g a ψ)
        let ρε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε z ↦ ε⁻¹ ^ d * ρ (ε⁻¹ • z)
        let Sε : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun ε a x ↦
          ∫ y, ρε ε (x - y) * u a y
        let gradSε : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → Vec d := fun ε a x l ↦
          fderiv ℝ (Sε ε a) x (EuclideanSpace.single l 1)
        let comm : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → Vec d := fun ε a x l ↦
          j a (fun y ↦ ρε ε (x - y) • Pi.single l 1) - (k x *ᵥ gradSε ε a x) l
        ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        let gradχ : EuclideanSpace ℝ (Fin d) → Vec d := fun x l ↦
          fderiv ℝ χ x (EuclideanSpace.single l 1)
        ∀ a b : Fin d,
          (IsSobolevPairing (3 / 4 * γ) L (g a fun x ↦ u b x • gradχ x)
              (j a fun x ↦ u b x • gradχ x) ∧
            IsSobolevPairing (3 / 4 * γ) L (g b fun x ↦ u a x • gradχ x)
              (j b fun x ↦ u a x • gradχ x)) ∧
          (∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ tsupport χ, ∀ c l : Fin d,
            IsSobolevPairing (3 / 4 * γ) L (g c fun y ↦ ρε ε (x - y) • Pi.single l 1)
              (j c fun y ↦ ρε ε (x - y) • Pi.single l 1)) ∧
          σ₀ * (∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω) a b =
            -(1 / 2) * (j a (fun x ↦ u b x • gradχ x) + j b (fun x ↦ u a x • gradχ x)) ∧
          Tendsto (fun ε ↦ (1 / 2) * ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0,
              χ x * (comm ε a x ⬝ᵥ gradSε ε b x + comm ε b x ⬝ᵥ gradSε ε a x))
            (𝓝[>] 0) (𝓝 (σ₀ * (∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω) a b)) :=
  by exact IntermittentField.Provider.energyMeasure_duchonRobert d hd cstar hcstar

end

end IntermittentField
