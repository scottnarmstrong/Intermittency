module

public import Homogenization.CoarseGraining.Definitions
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Reassembling normalized weighted patch pairings -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory

/-- The ratio of volumes of cubes whose side lengths differ by k triadic
scales equals the kth scale factor raised to dimension d. -/
theorem dirichlet_cube_volume_ratio {d : ℕ} (x y : Vec d) (m k : ℤ) :
    (volume (openCube y ((3 : ℝ) ^ (m + k)))).toReal =
      (((3 : ℝ) ^ k) ^ d) * (volume (openCube x ((3 : ℝ) ^ m))).toReal := by
  rw [Classical.volume_openCube_side _ (by positivity), Classical.volume_openCube_side _ (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow, mul_comm]

/-- A finite partition of the cell weight decomposes its weighted average
with the same volume ratio for every cutoff cube. -/
theorem dirichlet_patch_average {d : ℕ} {ι : Type*} (T : Finset ι) (m k : ℤ)
    (z : ι → Vec d) (ψ : Vec d → ℝ) (φ : ι → Vec d → ℝ) (g : Vec d → ℝ) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
    let Q := fun l => openCube (z l) ((3 : ℝ) ^ m)
    (∀ x ∉ U, ψ x = 0) →
    (∀ l ∈ T, ∀ x ∉ Q l, φ l x = 0) →
    (∀ x, ψ x = ∑ l ∈ T, φ l x) →
    (∀ l ∈ T, IntegrableOn (fun x => φ l x * g x) (Q l)) →
    volumeAverage U (fun x => ψ x * g x) =
      (((3 : ℝ) ^ k) ^ d)⁻¹ * ∑ l ∈ T, volumeAverage (Q l) (fun x => φ l x * g x) := by
  intro U Q hψ hφ hsum hi
  let f (l : ι) (x : Vec d) := φ l x * g x
  have hfz (l) (hl : l ∈ T) (x) (hx : x ∉ Q l) : f l x = 0 := by
    change φ l x * g x = 0
    rw [hφ l hl x hx, zero_mul]
  have hQ (l) : MeasurableSet (Q l) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hfi (l) (hl : l ∈ T) : Integrable (f l) volume := by
    have hh := (integrable_indicator_iff (hQ l)).mpr (hi l hl)
    exact hh.congr (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Q l
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hfz l hl x hx])
  have he (l) (hl : l ∈ T) : (∫ x in Q l, f l x) = ∫ x, f l x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hfz l hl)
  have he' : (∫ x in U, ψ x * g x) = ∫ x, ∑ l ∈ T, f l x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hψ x hx, zero_mul])]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [f, hsum x, Finset.sum_mul]
  let K := ((3 : ℝ) ^ k) ^ d
  change (volume U).toReal⁻¹ * (∫ x in U, ψ x * g x) =
    K⁻¹ * ∑ l ∈ T, (volume (Q l)).toReal⁻¹ * ∫ x in Q l, f l x
  rw [he', integral_finsetSum _ hfi, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [he l hl, show (volume U).toReal = K * (volume (Q l)).toReal from
    dirichlet_cube_volume_ratio (z l) 0 m k, mul_inv, mul_assoc]

end SpontaneousStochasticity.Dirmean
