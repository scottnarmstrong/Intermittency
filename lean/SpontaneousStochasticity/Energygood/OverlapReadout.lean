module

public import SpontaneousStochasticity.Energygood.OverlapGradient
public import SpontaneousStochasticity.Energygood.OverlapRoot
public import Algsuperdiff.Section4.Support.NormalizedL2
import SpontaneousStochasticity.Energygood.LoadScaling
import Homogenization.Besov.Positive.ExactOverlapScalarP

/-! # The overlap supremum and its centered L² readout -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- At the indices of sections/06-rate.tex:148, ABK Lemma C.2 controls
the whole positive overlap seminorm by the normalized negative gradient norm. -/
theorem exists_block_overlap_top_seminorm_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (u : H1Function (openCubeSet Q))
      (hu : ExactOverlapIntegrable Q u.toFun),
      exactOverlapTopSeminorm ⟨3 / 4, 2, by norm_num [ExactOverlapTopAdmissible]⟩ Q u.toFun hu ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((Q.scale : ℝ) / 4) *
          cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad) := by
  obtain ⟨C, hC, h⟩ := exists_block_overlap_gradient_bound d
  exact ⟨C, hC, fun Q u hu => iSup_le (h Q u hu)⟩

private theorem energygood_overlap_root_mean_eq {d : ℕ} (Q : TriadicCube d)
    (u : Vec d → ℝ) (hu : ExactOverlapIntegrable Q u) :
    exactOverlapRootMean Q u hu.root = volumeAverage (openCubeSet Q) u := by
  rw [exactOverlapRootMean, ← cubeAverage_eq_integral_normalizedCubeMeasure, cubeAverage, volumeAverage,
    volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

private theorem energygood_root_factor {d : ℕ} (Q : TriadicCube d) :
    exactOverlapRootWeight Q (3 / 4) = ENNReal.ofReal ((3 : ℝ) ^ (-((Q.scale : ℝ) * (3 / 4)))) := by
  unfold exactOverlapRootWeight
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
  congr 2
  · norm_num
  · ring

/-- Formula (C.2) reads the centered normalized L² fluctuation directly from
the top overlap cube, at the same normalization as the block estimate. -/
theorem exists_block_centered_potential_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (u : H1Function (openCubeSet Q)),
      ENNReal.ofReal ((3 : ℝ) ^ (-Q.scale) * normalizedL2On (openCubeSet Q)
        (fun x => u x - volumeAverage (openCubeSet Q) u.toFun)) ≤
      ENNReal.ofReal (C * cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad) := by
  obtain ⟨C, hC, htop⟩ := exists_block_overlap_top_seminorm_le d
  refine ⟨C, hC, ?_⟩
  intro Q u
  let hu := exactOverlapScalarPIntegrableOfMemLp Q FiniteLpExponent.two u.memL2_normalizedCubeMeasure
  let N := cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad
  let L := normalizedL2On (openCubeSet Q) (fun x => u x - volumeAverage (openCubeSet Q) u.toFun)
  let r := ENNReal.ofReal ((3 : ℝ) ^ (-((Q.scale : ℝ) / 4)))
  have he := (block_exactOverlap_root_oscillation_le Q (3 / 4) u.toFun hu).trans (htop Q u hu)
  rw [energygood_overlap_root_mean_eq Q u.toFun hu,
    block_centered_eLpNorm_eq Q u _ Filter.EventuallyEq.rfl, energygood_root_factor] at he
  change ENNReal.ofReal _ * ENNReal.ofReal L ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((Q.scale : ℝ) / 4) * N) at he
  have H := mul_le_mul_right he r
  dsimp only [r] at H
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ (-((Q.scale : ℝ) * (3 / 4)))),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at H
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hleft : (3 : ℝ) ^ (-((Q.scale : ℝ) / 4)) *
      ((3 : ℝ) ^ (-((Q.scale : ℝ) * (3 / 4))) * L) = (3 : ℝ) ^ (-Q.scale) * L := by
    rw [← mul_assoc, ← Real.rpow_add h3, ← Real.rpow_intCast]
    push_cast
    congr 2
    ring
  have hright : (3 : ℝ) ^ (-((Q.scale : ℝ) / 4)) * (C * (3 : ℝ) ^ ((Q.scale : ℝ) / 4) * N) =
      C * N := by
    rw [show (3 : ℝ) ^ (-((Q.scale : ℝ) / 4)) * (C * (3 : ℝ) ^ ((Q.scale : ℝ) / 4) * N) =
      ((3 : ℝ) ^ (-((Q.scale : ℝ) / 4)) * (3 : ℝ) ^ ((Q.scale : ℝ) / 4)) * (C * N) by ring,
      ← Real.rpow_add h3, neg_add_cancel, Real.rpow_zero, one_mul]
  rwa [hleft, hright] at H

end SpontaneousStochasticity.Energygood
