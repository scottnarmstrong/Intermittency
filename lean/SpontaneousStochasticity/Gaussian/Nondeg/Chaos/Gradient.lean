module

public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Koopman
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Horizontal gradients in the first chaos

The scalar orthogonal projection applies to each component of an ABK vector
field. Commutation with the Koopman orbit gives the derivative of the
projected scalar.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open Homogenization MeasureTheory

variable {d : ℕ} {psi : Vec d → ℝ}

private noncomputable def chaosCoordinateLine (i : Fin d) : ℝ →L[ℝ] HilbertVec d :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i 1)

private theorem chaosCoordinateLine_apply (i j : Fin d) (r : ℝ) :
    chaosCoordinateLine i r j = if i = j then r else 0 := by
  change (r • PiLp.single 2 i 1 : HilbertVec d) j = _
  rw [PiLp.smul_apply, PiLp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

private theorem chaos_coord_compLpL {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (i j : Fin d) (f : ScalarL2 μ) :
    vectorL2Coord j ((chaosCoordinateLine i).compLpL 2 μ f) = if i = j then f else 0 := by
  have he := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j).coeFn_compLpL
    ((chaosCoordinateLine i).compLpL 2 μ f)
  apply Lp.ext
  filter_upwards [he, (chaosCoordinateLine i).coeFn_compLpL f, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂ h₃
  change (vectorL2Coord j ((chaosCoordinateLine i).compLpL 2 μ f)) x = _
  change (vectorL2Coord j ((chaosCoordinateLine i).compLpL 2 μ f)) x =
    ((chaosCoordinateLine i).compLpL 2 μ f) x j at h₁
  rw [h₁, h₂, chaosCoordinateLine_apply]
  split
  · rfl
  · exact h₃.symm

/-- Componentwise first-chaos projection on ABK's Euclidean-vector-valued L². -/
noncomputable def firstChaosVectorProjection (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure :=
  ∑ i, (chaosCoordinateLine i).compLpL 2 _
    ((firstChaos hpsi gamma a).starProjection (vectorL2Coord i F))

theorem vectorL2Coord_firstChaosVectorProjection (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (j : Fin d) (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    vectorL2Coord j (firstChaosVectorProjection hpsi gamma a F) =
      (firstChaos hpsi gamma a).starProjection (vectorL2Coord j F) := by
  rw [firstChaosVectorProjection, map_sum]
  simp only [chaos_coord_compLpL, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Orthogonal projection onto the first chaos preserves full strong horizontal gradients. -/
theorem _root_.Algsuperdiff.Probability.Stationary.HasHorizontalGradient.firstChaos
    (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    {φ : ScalarL2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure}
    {G : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure} :
    letI := gaussianChaos_invariant hpsi gamma a
    HasHorizontalGradient φ G →
      HasHorizontalGradient ((SpontaneousStochasticity.Gaussian.firstChaos hpsi gamma a).starProjection φ)
        (firstChaosVectorProjection hpsi gamma a G) := by
  let := gaussianChaos_invariant hpsi gamma a
  intro h i
  rw [vectorL2Coord_firstChaosVectorProjection]
  have hQ := ((SpontaneousStochasticity.Gaussian.firstChaos hpsi gamma a).starProjection).hasFDerivAt
    |>.comp_hasDerivAt 0 (h i)
  simpa only [Function.comp_def, starProjection_firstChaos_koopman_comm] using hQ

end SpontaneousStochasticity.Gaussian
