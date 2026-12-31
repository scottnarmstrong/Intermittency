module

public import SpontaneousStochasticity.Classical.CampanatoAverages
public import Homogenization.Sobolev.H1.Algebra.H1Function
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-! # Spatial oscillations on the support of the mollifier -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Restricting the observation to the mollifier cube costs only the
square root of the volume ratio. -/
theorem reinsertion_oscillation_on_mollifier_cube {d : ℕ} (m : ℤ)
    (u : Vec d → ℝ)
    (hu : MemLp u 2 (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))))) :
    Classical.normalizedCubeOscillation (openCube (0 : Vec d) ((3 : ℝ) ^ m)) u ≤
      Real.sqrt ((9 : ℝ) ^ d) *
        Classical.normalizedCubeOscillation (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))) u := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))
  have hsub : Q ⊆ U := Dirmean.dirichlet_openCube_mono 0 (by omega)
  let : IsFiniteMeasure (volume.restrict Q) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)).isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volume.restrict U) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (m + 2))).isFiniteMeasure_restrict_volume
  have hQ : volume Q = ENNReal.ofReal (((3 : ℝ) ^ m) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hU : volume U = ENNReal.ofReal (((3 : ℝ) ^ (m + 2)) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hQ₀ : 0 < (volume Q).toReal := by
    rw [hQ, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hU₀ : 0 < (volume U).toReal := by
    rw [hU, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hratio : (volume U).toReal / (volume Q).toReal = (9 : ℝ) ^ d := by
    rw [hQ, hU, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      zpow_add₀ (by norm_num), mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    norm_num
  have huQ := hu.mono_measure (Measure.restrict_mono_set volume hsub)
  have hdiff : MemLp (fun x => u x - volumeAverage U u) 2 (volume.restrict U) :=
    hu.sub (memLp_const _)
  have hmin := Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_sub_average_le_sub_const
    (by rw [hQ]; positivity : 0 < volume Q) (hQ.trans_ne ENNReal.ofReal_ne_top)
    (huQ.integrable one_le_two) huQ.integrable_sq (volumeAverage U u)
  have htransfer := normalizedL2On_le_of_subset hsub hU₀ hQ₀ hdiff.integrable_sq
  rw [hratio] at htransfer
  exact hmin.trans htransfer

/-- A signed half-combination has oscillation bounded by the sum of
the two oscillations on the same cube. -/
theorem reinsertion_half_oscillation_le {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (u v : H1Function U) (t : ℝ) (ht : ‖t‖ = 1) :
    Classical.normalizedCubeOscillation U ((1 / 2 : ℝ) • (u + t • v)).toFun ≤
      Classical.normalizedCubeOscillation U u.toFun + Classical.normalizedCubeOscillation U v.toFun := by
  simp only [SpontaneousStochasticity.Blocksetup.blocksetup_oscillation_eq_norm,
    H1Function.toScalarL2_smul, H1Function.toScalarL2_add, map_add, map_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := norm_add_le (subAverageValueCLM u.toScalarL2) (t • subAverageValueCLM v.toScalarL2)
  rw [norm_smul, ht, one_mul] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h

end SpontaneousStochasticity.Reinsert
