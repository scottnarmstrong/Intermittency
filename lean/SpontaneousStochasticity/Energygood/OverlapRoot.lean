module

public import Homogenization.Besov.Positive.ExactOverlap
import Homogenization.Multiscale.OverlapLp

/-! # The root-scale readout of the scalar overlap seminorm -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory
open scoped ENNReal

/-- At depth zero the only overlapping cube is the parent itself. This
reads off the centered L² oscillation from the supremum in ABK (C.2). -/
theorem block_exactOverlap_root_oscillation_le {d : ℕ} (Q : TriadicCube d)
    (s : ℝ) (u : Vec d → ℝ) (hu : ExactOverlapIntegrable Q u) :
    exactOverlapRootWeight Q s *
      eLpNorm (fun x => u x - exactOverlapRootMean Q u hu.root) 2 (normalizedCubeMeasure Q) ≤
      ⨆ j : ℕ, exactOverlapDepthTerm Q s 2 u hu j := by
  let D := ScalarOverlap.centersAtDepth Q 0
  let R := ScalarOverlap.middleChildCube Q
  have hD : D = {R} := ScalarOverlap.centersAtDepth_zero Q
  have hR : R ∈ D := by rw [hD]; exact Finset.mem_singleton_self R
  let a := exactOverlapLocalOscillation R 2 u (hu.overlap 0 R hR)
  have hterm : exactOverlapDepthTerm Q s 2 u hu 0 = exactOverlapRootWeight Q s * a := by
    have hsum : D.attach.sum (fun S =>
        exactOverlapLocalOscillation S.1 2 u (hu.overlap 0 S.1 S.2) ^ (2 : ℝ)) = a ^ (2 : ℝ) := by
      classical
      have hattach : D.attach = {⟨R, hR⟩} := by
        ext S
        have hmem : S.1 = R := Finset.mem_singleton.mp (hD ▸ S.2)
        have he : S = ⟨R, hR⟩ := Subtype.ext hmem
        simp [he]
      rw [hattach, Finset.sum_singleton]
    rw [exactOverlapDepthTerm_eq, exactOverlapDepthWeight_zero, exactOverlapDepthAverage_eq]
    change exactOverlapRootWeight Q s *
      (((D.card : ℝ≥0∞)⁻¹) * D.attach.sum (fun S =>
        exactOverlapLocalOscillation S.1 (ENNReal.ofReal 2) u
          (hu.overlap 0 S.1 S.2) ^ (2 : ℝ))) ^ ((2 : ℝ)⁻¹) = _
    rw [show ENNReal.ofReal 2 = 2 by norm_num, hsum]
    have hc : D.card = 1 := by rw [hD, Finset.card_singleton]
    rw [hc, Nat.cast_one, inv_one, one_mul, ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)]
  have ha : a =
      eLpNorm (fun x => u x - exactOverlapRootMean Q u hu.root) 2 (normalizedCubeMeasure Q) := by
    have hμ : ScalarOverlap.normalizedCubeMeasure R = normalizedCubeMeasure Q :=
      ScalarOverlap.normalizedCubeMeasure_middleChildCube Q
    have hmean : exactOverlapLocalMean R u (hu.overlap 0 R hR) = exactOverlapRootMean Q u hu.root := by
      unfold exactOverlapLocalMean exactOverlapRootMean
      rw [hμ]
    unfold a exactOverlapLocalOscillation
    rw [hmean, hμ]
  rw [← ha, ← hterm]
  exact le_iSup (fun j => exactOverlapDepthTerm Q s 2 u hu j) 0

end SpontaneousStochasticity.Energygood
