module

public import QuenchedIntermittency.Ext.UpdB.OrderLimits.Main
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Coincidence
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Main

/-! # Quenched and annealed exponents coincide below the critical coefficient

Section 11, Step 8(b) (`sections/12-order.tex:428-517`), from the lower profile of Step 6. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

/-- Step 8(b) of the proof of Theorem 3.19 (`12-order.tex:428–441, 591`): the same conclusion for the laws of
the shell with a given profile, below the critical coefficient. A profile function `Υ` and `Λ > 0` come first,
then the threshold `γ_cr`, then every law of the shell `ρ` whose profile is `Υ` and whose critical coefficient
exceeds `Λ`; so `γ_cr` is uniform over all such laws (this is what Corollary 3.20(b) uses at the Gaussian
profile `λ²/(2(d+2))`). -/
theorem spatialAvg_coincide_below_critical (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Υ : ℝ → ℝ) (Λ : ℝ), 0 < Λ →
    ∃ γcr : ℝ, 0 < γcr ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      strainProfile cstar ρ hρ₀ = Υ → (Λ : EReal) < criticalCoeff cstar ρ hρ₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γcr →
      2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      let pmax : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf μf : ℝ → ℝ,
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ x : ℝ, IsDissipationExponent M q x ↔ x = μf q) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ (N : ℤ), 2 ≤ N →
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
            (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
              (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
        cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
        let I : ℕ → Set (Fin d → ℤ) := fun k ↦
          {y | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        let Q : ℕ → (Fin d → ℤ) → Set (Vec d) := fun k y ↦
          cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (∀ p ∈ Set.Icc (2 : ℝ) pmax,
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
                  (-((k : ℤ) + 2)) ω) ξ) ^ p)) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (ξf p : EReal))) ∧
          ∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2),
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                vecDot ξ (matVecMul (((volume (Q k y)).toReal)⁻¹ • μ ω (Q k y)) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (μf q : EReal)) :=
  belowCriticalInput_of_lower_profile d hd cstar hcstar (structureFn_lower_profile d hd cstar hcstar)

end

end QuenchedIntermittency
