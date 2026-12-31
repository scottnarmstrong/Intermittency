module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Frozen.Defs.sobolevPairing
import IntermittentField.Signed.DR.Limit
import IntermittentField.Signed.Flux.Polar
import IntermittentField.Signed.Flux.Mollifier
import IntermittentField.Frozen.sobolevPairing_eq
import IntermittentField.Frozen.existsUnique_isInviscidLimit

/-! Proof of the theorem `IntermittentField.energyMeasure_duchonRobert` (`sections/01-statements.tex:192-204`,
`sections/07-inviscid.tex:186-225, 274-276`). With `γ_A` the minimum of the constants of `sgflux_polar`, `sgflux_ae`,
`existsUnique_isInviscidLimit` and `sgflux_sigma_pos`, almost surely: the first conjunct and the first line are
`sgflux_polar`; the second conjunct is `sgflux_admissible_mollifier` with `sgflux_ae`; the ε-limit is `sgdr_limit`
(integration by parts against `∇·j_a = 0`, skewness of `𝐤_0`, and `S_ε → id` on `H^{s₀}`), whose limit is the first
line. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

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
            (𝓝[>] 0) (𝓝 (σ₀ * (∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω) a b)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hpolar⟩ := sgflux_polar d hd cstar hcstar
  obtain ⟨γ₂, h₂, h₂', hAe⟩ := sgflux_ae d hd cstar hcstar
  obtain ⟨γ₃, h₃, hU⟩ := existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γ₄, h₄, hpos⟩ := sgflux_sigma_pos d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),
    fun γ hγ hle M hM hrot σ₀ hσ μ hμ ρ hρ heven hnn hint hsupp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hle
  have hσpos := hpos γ hγ l4 M hM hrot σ₀ hσ
  filter_upwards [hpolar γ hγ l1 M hM hrot ⟨σ₀, hσpos⟩ hσ μ hμ, hAe γ hγ l2 M hM hrot ⟨σ₀, hσpos⟩ hσ,
    hU γ hγ l3 M hM hrot] with ω hpol hP hUω
  obtain rfl : M.gamma = γ := hM.1
  intro L u k g j ρε Sε gradSε comm χ h1 h2 h3 gradχ a b
  have hγ' : 0 < M.gamma ∧ M.gamma ≤ 1 / 32 := ⟨hγ, l2.trans h₂'⟩
  have hpa := hpol χ h1 h2 h3 a b
  have hj : ∀ c ψ, ivbalAdmissible M.gamma (sgfluxVec ψ) →
      j c ψ = ivbalFlux M.gamma ⟨σ₀, hσpos⟩ ω (Pi.single c 1) (sgfluxVec ψ) :=
    fun c ψ hψ ↦ sobolevPairing_eq (hP.2 c ψ hψ)
  refine ⟨hpa.1, ?_, hpa.2, ?_⟩
  · filter_upwards [sgflux_admissible_mollifier hγ hρ hsupp h2.isCompact h3] with ε hε x hx c l
    have hψ := hε x hx l
    rw [hj c _ hψ]
    exact hP.2 c _ hψ
  · rw [hpa.2]
    exact sgdr_limit M hγ' ⟨σ₀, hσpos⟩ hP.1 (fun c ↦ hUω 0 _) j hj hρ heven hnn hint hsupp h1 h2 h3 a b

end

end IntermittentField.Provider
