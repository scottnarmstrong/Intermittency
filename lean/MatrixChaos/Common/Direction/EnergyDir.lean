module

public import MatrixChaos.Frozen.Defs.energyDir
import MatrixChaos.Common.Radon.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Directional densities and the trace decomposition

For a symmetric positive Radon matrix measure `(ν, dens)` (trace-normalized), the directional densities
`x ↦ e ⬝ᵥ (dens x *ᵥ e)` are measurable and bounded, and along an orthonormal basis the measure `ν` is the sum of
the directional energy measures `energyDir`. Used by Lemma 12.2 (`localDim_energyDir`) and Lemma 12.6.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Direction

variable {d : ℕ}

/-- The directional density `x ↦ e ⬝ᵥ (dens x *ᵥ e)` of a symmetric positive Radon matrix measure is measurable, as an
`ℝ≥0∞`-valued function. -/
theorem measurable_direction_density
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h𝓜 : IsSymPosRadon ν dens) (e : Fin d → ℝ) :
    Measurable (fun x => ENNReal.ofReal (e ⬝ᵥ (dens x *ᵥ e))) := by
  simp only [dot_mulVec_eq_sum_sum]
  exact (Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun i _ =>
      ((h𝓜.measurable_apply i j).const_mul (e i)).mul_const (e j)).ennreal_ofReal

/-- The directional density is at most `∑ j, ∑ i, |e i| * |e j|`, since the density entries are at most `1` in absolute value. -/
theorem direction_density_le
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h𝓜 : IsSymPosRadon ν dens) (e : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    e ⬝ᵥ (dens x *ᵥ e) ≤ ∑ j : Fin d, ∑ i : Fin d, |e i| * |e j| := by
  rw [dot_mulVec_eq_sum_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  calc
    e i * dens x i j * e j ≤ |e i * dens x i j * e j| := le_abs_self _
    _ = |e i| * |dens x i j| * |e j| := by rw [abs_mul, abs_mul]
    _ ≤ |e i| * 1 * |e j| := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h𝓜.abs_apply_le_one x i j) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by rw [mul_one]

/-- The directional energy measures are locally finite. -/
theorem isLocallyFiniteMeasure_energyDir
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h𝓜 : IsSymPosRadon ν dens) (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) :
    IsLocallyFiniteMeasure (energyDir ν dens h𝓜 e he) := by
  have := h𝓜.locallyFinite
  have : IsLocallyFiniteMeasure (ν.withDensity fun _ =>
      ENNReal.ofReal (∑ j : Fin d, ∑ i : Fin d, |e i| * |e j|)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  exact Measure.isLocallyFiniteMeasure_of_le (withDensity_mono (.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (direction_density_le h𝓜 e x)))

/-- The diagonal of the matrix in the given orthonormal basis sums to its trace. -/
theorem sum_direction_quadratic_eq_trace (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → Fin d → ℝ) (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) :
    (∑ i, b i ⬝ᵥ (A *ᵥ b i)) = A.trace := by
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of b
  have hB : B * Bᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply]
    exact hb i j
  have hBt : Bᵀ * B = 1 := mul_eq_one_comm.mp hB
  have hdiag (i : Fin d) : ((B * A) * Bᵀ) i i = b i ⬝ᵥ (A *ᵥ b i) := by
    rw [Matrix.mul_apply', Matrix.mul_apply_eq_vecMul, dotProduct_mulVec]
    rfl
  calc
    _ = ((B * A) * Bᵀ).trace := Finset.sum_congr rfl fun i _ => (hdiag i).symm
    _ = A.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBt, one_mul]

/-- Along an orthonormal basis `b`, the measure `ν` is the sum of the directional energy measures
`energyDir ν dens h𝓜 (b i)`. -/
theorem trace_eq_sum_energyDir
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h𝓜 : IsSymPosRadon ν dens)
    (b : Fin d → Fin d → ℝ) (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) :
    ν = Measure.sum (fun i : Fin d => energyDir ν dens h𝓜 (b i) (by simpa using hb i i)) := by
  ext1 S hS
  have hsum (x : EuclideanSpace ℝ (Fin d)) :
      (∑ i : Fin d, ENNReal.ofReal (b i ⬝ᵥ (dens x *ᵥ b i))) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      simpa only [star_trivial] using (h𝓜.posSemidef x).dotProduct_mulVec_nonneg (b i)),
      sum_direction_quadratic_eq_trace _ b hb, h𝓜.trace_eq_one x, ENNReal.ofReal_one]
  rw [Measure.sum_apply _ hS, tsum_fintype]
  simp only [energyDir, withDensity_apply _ hS]
  rw [← lintegral_finsetSum _ (fun i _ => measurable_direction_density h𝓜 (b i))]
  simp only [hsum, lintegral_const, one_mul, Measure.restrict_apply_univ]

end MatrixChaos.Direction
