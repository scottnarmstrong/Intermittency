module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Ambient.Euclidean
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.CoarseGraining.Definitions

/-! # The fractional and mixed norms of the paper.

Adapted from `AnomalousScaling/Prelim/Defs/Seminorms.lean` and
`AnomalousScaling/Prelim/HomogDet/CompareNorms.lean`. The mixed norm uses the fixed order `1/4`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal

namespace AZCondensed.Prelim

variable {d : ℕ}

/-- The normalized fractional seminorm, with only the outer integral normalized. -/
@[expose] noncomputable def fracSeminorm (s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ((volume U)⁻¹ * ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g x - g y)) *
    ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * s))) ^ (1 / 2 : ℝ)

/-- `N_L(g,Q) = ‖g‖_{L̲²(Q)} + 3^{L/4}[g]_{H̲^{1/4}(Q)}`. -/
@[expose] noncomputable def fracFullNorm (L : ℤ) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (normalizedL2On U (fun x ↦ euclideanNorm (g x))) +
    ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) * fracSeminorm (1 / 4) U g

/-- The fractional difference seminorm is invariant under adding a constant. -/
theorem fracSeminorm_sub_const (s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) (a : Vec d) :
    fracSeminorm s U (fun x ↦ g x - a) = fracSeminorm s U g := by
  simp only [fracSeminorm, sub_sub_sub_cancel_right]

/-- The fractional difference seminorm depends only on the almost-everywhere class. -/
theorem fracSeminorm_congr_ae (s : ℝ) (U : Set (Vec d)) {g g' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] g') : fracSeminorm s U g = fracSeminorm s U g' := by
  unfold fracSeminorm
  refine congrArg (fun I ↦ ((volume U)⁻¹ * I) ^ (1 / 2 : ℝ)) (lintegral_congr_ae ?_)
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- Pointwise Hölder `1/2` quotient supremum. -/
@[expose] noncomputable def holderHalfSup (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal (euclideanNorm (g x - g y) / (euclideanDist x y) ^ (1 / 2 : ℝ))

/-- The Hölder seminorm of the almost-everywhere field, infinite when it has no Hölder
representative. -/
@[expose] noncomputable def holderHalfSeminorm (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨅ (g' : Vec d → Vec d) (_ : g' =ᵐ[volume.restrict U] g), holderHalfSup U g'

/-- The dimensionless forcing budget, at a positive homogenized diffusivity `σ`. -/
@[expose] noncomputable def forcingBudget (σ : ℝ) (k : ℤ) (U : Set (Vec d))
    (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2)) * holderHalfSeminorm U g

end AZCondensed.Prelim
