module

public import SpontaneousStochasticity.Riesz.StationaryLpBound
public import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm

/-! # Stationary transference with the optimal Euclidean constant -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization Grad
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- At each finite exponent (p \ge 2), the stationary projection has norm bounded
by the optimal Euclidean (L^p) projection constant. -/
theorem shellPotentialProjection_memLp_eLpNorm_le_LpNorm
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P) {p : ℝ} (hp : 2 ≤ p)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure) :
    let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
        euclideanGradientProjectionLpNorm d (ENNReal.ofReal p) *
          eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure := by
  dsimp only
  rw [← rieszStationaryMultiplier_eq_shellPotentialProjection hP]
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  exact rieszStationaryMultiplier_memLp_eLpNorm_le_of_euclidean_bound hd hP hp _
    (euclideanGradientProjectionLpNorm_lt_top hd h1 ENNReal.ofReal_lt_top).ne
    (euclideanGradientProjection_memLp_eLpNorm_le_LpNorm hd h1 ENNReal.ofReal_lt_top) F hF

end SpontaneousStochasticity.Riesz
