module

public import SpontaneousStochasticity.Radial.PhysicalComparison
import SpontaneousStochasticity.Reinsert.LoadMoments

/-! # The two probability moments of the physical radial budget -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open MeasureTheory Radial FractionalNecas
open scoped ENNReal

section

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (z : Vec d) (k : ℤ)
  (a : Ω → CoeffOn (cubeDomain (originCube d k))) (ν σ : ℝ)
  (w : Ω → H1Function (openCube z ((3 : ℝ) ^ k))) (g : Ω → Vec d → Vec d)

/-- The physical radial budget of sections/05-contraction.tex:331 has the
order-ten moment obtained by Hölder from its defect, energy, and fractional
load. The inverse diffusivity is included in the definition of the load. -/
theorem reinsertion_physical_first_radial_budget_moment :
    let Q := originCube d k
    let r := (3 : ℝ) ^ k
    let E := fun ω => ENNReal.ofReal (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q (a ω)) (scalarMatrix σ))
    let D := fun ω => (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec ((w ω).grad x)) 2 (necasCubeMeasure z r)
    let L := fun ω => (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two (g ω)) 2
        ((necasCubeMeasure z r).prod (volume.restrict (openCube z r)))
    MemLp E 80 μ → MemLp D 20 μ → MemLp L (ENNReal.ofReal (40 / 3)) μ →
    let b := fun ω => radialPhysicalBudget z k (a ω) ν σ (w ω) (g ω)
    MemLp b 10 μ ∧ eLpNorm b 10 μ ≤ eLpNorm E 20 μ * eLpNorm D 20 μ +
      (1 + eLpNorm E 80 μ ^ 2) * eLpNorm L (ENNReal.ofReal (40 / 3)) μ := by
  intro Q r E D L hE hD hL b
  have he : b = fun ω => E ω * D ω + (1 + E ω ^ 2) * L ω := by
    funext ω
    dsimp only [b, radialPhysicalBudget, r, E, D, L, Q]
    simp only [mul_assoc]
  rw [he]
  exact reinsertion_first_radial_budget_moment hE hD hL

/-- The order-four moment of the physical radial budget in
sections/05-contraction.tex:346 uses the separate order-24/5 moment of the
load and order-24 moment of the defect multiplier. -/
theorem reinsertion_physical_even_radial_budget_moment :
    let Q := originCube d k
    let r := (3 : ℝ) ^ k
    let E := fun ω => ENNReal.ofReal (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q (a ω)) (scalarMatrix σ))
    let D := fun ω => (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec ((w ω).grad x)) 2 (necasCubeMeasure z r)
    let L := fun ω => (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two (g ω)) 2
        ((necasCubeMeasure z r).prod (volume.restrict (openCube z r)))
    MemLp E 48 μ → MemLp D 8 μ → MemLp L (ENNReal.ofReal (24 / 5)) μ →
    let b := fun ω => radialPhysicalBudget z k (a ω) ν σ (w ω) (g ω)
    MemLp b 4 μ ∧ eLpNorm b 4 μ ≤ eLpNorm E 8 μ * eLpNorm D 8 μ +
      (1 + eLpNorm E 48 μ ^ 2) * eLpNorm L (ENNReal.ofReal (24 / 5)) μ := by
  intro Q r E D L hE hD hL b
  have he : b = fun ω => E ω * D ω + (1 + E ω ^ 2) * L ω := by
    funext ω
    dsimp only [b, radialPhysicalBudget, r, E, D, L, Q]
    simp only [mul_assoc]
  rw [he]
  exact reinsertion_even_radial_budget_moment hE hD hL

end

end SpontaneousStochasticity.Reinsert
