module

public import SpontaneousStochasticity.Endpoint.MatrixEndpoint
public import SpontaneousStochasticity.Endpoint.Logarithmic
import SpontaneousStochasticity.Domain.EndpointDefect

/-!
# The endpoint commutator sum vanishes (07:244-246)

`sections/07-inviscid.tex:244-246`. For a continuous bounded matrix field `κ'` with the logarithmic modulus of
SS (10.36) and `w ∈ L²` with the logarithmic endpoint condition (10.37), SS
`exists_matrix_endpoint_commutator_sum` gives the summable commutator series and the flux `J = κ'∇w` (`T`,
`z`: the characterization used by SS's `domain_endpoint_flux_agrees`), and harmonic summability
(`domain_endpoint_zero_of_commutator_series`) forces every limit `D` of the cutoff commutator integrals
`I_n = ∫ χ (S_n J - κ' ∇S_n w) · ∇S_n w` (`S_n` = SS's dyadic mollifier) to vanish.

Matching with the pathwise expression of the rigidity lemma: for real `w = χ'u`, `κ' = χ'k₀` the integral
`I_n` equals SS's `domainCommutatorIntegral κ' w χ 1 (fun i ↦ ∑ j, J i j) n` (real parts of the entries).
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology Homogenization LineDeriv TemperedDistribution SpontaneousStochasticity SpontaneousStochasticity.Endpoint
open scoped ENNReal Matrix.Norms.Elementwise Distributions SchwartzMap

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => EuclideanSpace ℂ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "e" i => EuclideanSpace.single (𝕜 := ℝ) i 1

/-- **Vanishing of the endpoint commutator** (07:244-246): the limit of the cutoff commutator integrals of
a field `κ'` with the modulus (10.36) and a function `w` with (10.37) is zero. The flux `J` and its
characterization are those of SS's `exists_matrix_endpoint_commutator_sum`. -/
theorem ivsob_commutator_zero {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (κ : E → Matrix (Fin d) (Fin d) ℝ) (hκ : Continuous κ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hbound : ∀ x, ‖κ x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖κ x - κ y‖ ≤ A * endpointModulus gamma l)
    (u : L²) (hu : MemLogarithmicEndpoint gamma u) (χ : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hχ : ∀ x, |χ x| ≤ C) :
    let θ := 3 * gamma / 4
    ∃ (T : Fin d → Fin d → (L² →L[ℂ] L²)) (J : Fin d → Fin d → 𝓢'(E, ℂ)) (z : Fin d → Fin d → L²),
      (∀ i j, B (-θ) (lineDerivOp (e j) (ι₂ u)) = ι₂ (z i j) ∧
        (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t → (∀ᵐ y ∂volume, g y = κ y i j • f y) →
          B θ (ι₂ g) = ι₂ x → T i j t = x) ∧
        B (-θ) (J i j) = ι₂ (ContinuousLinearMap.adjoint (T i j) (z i j))) ∧
      let g := fun (n : ℕ) (x : E) (i : Fin d) => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x (e i)
      let F := fun (n : ℕ) (x : E) => (WithLp.toLp 2 fun i =>
        dyadicSmoothDistribution n (∑ j, J i j) x - ∑ j, κ x i j • g n x j : Y)
      let G := fun (n : ℕ) (x : E) => (WithLp.toLp 2 (g n x) : Y)
      ∀ D : ℝ, Tendsto (fun n : ℕ ↦ ∫ x, χ x * vecDot (fun i ↦ (F n x i).re) (fun i ↦ (G n x i).re))
        atTop (𝓝 D) → D = 0 := by
  obtain ⟨T, J, z, hz, hFG, hsum⟩ := exists_matrix_endpoint_commutator_sum hγ hγ' κ hκ A M hA hM hbound hmod u hu
  exact ⟨T, J, z, hz, fun D hD ↦ SpontaneousStochasticity.Domain.domain_endpoint_zero_of_commutator_series χ C hC hχ _ _
    (fun n ↦ (hFG n).1) (fun n ↦ (hFG n).2) hsum D hD⟩

end IntermittentField
