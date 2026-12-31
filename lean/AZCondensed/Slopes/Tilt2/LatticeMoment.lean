module

public import AZCondensed.TwoLevel.StartupB.Grid
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import AZCondensed.Prelim.Grid.Cover

/-! # Integrals of the finite spatial averages in the Taylor estimate. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integration of a nonnegative lattice average is the arithmetic mean of the
integrals of its terms. -/
theorem lintegral_latticeAverage_eq_sum {n k : ℤ} (hnk : n ≤ k)
    (z : Vec d) (f : Ω → Vec d → ℝ) (hf₀ : ∀ ω x, 0 ≤ f ω x)
    (hf : ∀ i ∈ cellIndex d n k,
      AEMeasurable (fun ω ↦ f ω (z + triadicLatticePoint n i)) μ) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n k (f ω)) ∂μ) =
      (∑ i ∈ latticeCubeFinset d n k, ∫⁻ ω, ENNReal.ofReal (f ω (z + triadicLatticePoint n i)) ∂μ) /
        (3 ^ (d * (k - n).toNat) : ℕ) := by
  let I := latticeCubeFinset d n k
  let N := 3 ^ (d * (k - n).toNat)
  have he (ω : Ω) : ENNReal.ofReal (latticeAverage z n k (f ω)) =
      (∑ i ∈ I, ENNReal.ofReal (f ω (z + triadicLatticePoint n i))) / (N : ℝ≥0∞) := by
    rw [TwoLevel.latticeAverage_eq_sum hnk, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hf₀ _ _]
    simp only [N, I, ENNReal.ofReal_natCast]
  simp_rw [he, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (by simp [N]), lintegral_finsetSum']
  intro i hi
  exact (hf i ((mem_latticeCubeFinset_iff hnk i).1 hi)).ennreal_ofReal

/-- A common bound on the component integrals bounds their spatial mean. -/
theorem lintegral_latticeAverage_le {n k : ℤ} (hnk : n ≤ k)
    (z : Vec d) (f : Ω → Vec d → ℝ) (hf₀ : ∀ ω x, 0 ≤ f ω x) {B : ℝ≥0∞}
    (hf : ∀ i ∈ cellIndex d n k,
      let x := z + triadicLatticePoint n i
      AEMeasurable (fun ω ↦ f ω x) μ ∧ (∫⁻ ω, ENNReal.ofReal (f ω x) ∂μ) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n k (f ω)) ∂μ) ≤ B := by
  rw [lintegral_latticeAverage_eq_sum hnk z f hf₀ fun i hi ↦ (hf i hi).1]
  apply (ENNReal.div_le_iff (by positivity) (by simp)).2
  calc
    _ ≤ ∑ _ ∈ latticeCubeFinset d n k, B := Finset.sum_le_sum fun i hi ↦
      (hf i ((mem_latticeCubeFinset_iff hnk i).1 hi)).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, latticeCubeFinset_card hnk, mul_comm, ← pow_mul]

end AZCondensed.Slopes
