module

public import AZCondensed.Prelim.Necas3.Pairing
public import AZCondensed.Prelim.Necas2.SkewBands
import AZCondensed.Prelim.Necas3.SkewPoisson
import AZCondensed.Prelim.Necas3.DualOsc

/-! # The three cube Poisson estimates with one dimensional constant. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal NNReal

namespace AZCondensed.Necas

open AZCondensed.Prelim

/-- Lemma 3.2.
A divergence-form Poisson solution on a cube satisfies the centered pairing,
the normalized L² estimate, and the skew-forced mixed fractional estimate. -/
theorem exists_cube_poisson_estimates (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ t : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (t.grad x)) =
            ∫ x in cube z k, vecDot (F x) (t.grad x)) →
        (ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            poissonBesovBudget z k L F) ∧
        (ENNReal.ofReal ((3 : ℝ) ^ (-k) * normalizedL2On (cube z k) v.toFun) ≤
          ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4)) *
            besovNegNorm (1 / 4) z k F) ∧
        ∀ (K : Vec d → Mat d),
          (∀ i j, ∃ M : ℝ≥0, LipschitzOnWith M (fun x ↦ K x i j) (cube z k)) →
          (∀ x ∈ cube z k, matTranspose (K x) = -K x) →
          ∀ w : H10Function (cube z k),
            (∀ t : H10Function (cube z k),
              (∫ x in cube z k, vecDot (w.grad x) (t.grad x)) =
                ∫ x in cube z k, vecDot (matVecMul (K x) (v.grad x)) (t.grad x)) →
            let M := (eLpNormEssSup (fun x ↦ matrixOperatorNorm (K x)) (volumeMeasureOn (cube z k))).toReal
            let B := (eLpNormEssSup (fun x ↦ ‖skewMatrixDerivative K x‖) (volumeMeasureOn (cube z k))).toReal
            fracFullNorm L (cube z k) w.grad ≤
              ENNReal.ofReal (C * (M + (3 : ℝ) ^ L * B)) * poissonBesovBudget z k L F := by
  obtain ⟨A, hA, hpair⟩ := exists_abs_poisson_pairing_le d
  obtain ⟨B, _, hvalue⟩ := exists_poisson_l2_le_besov d
  obtain ⟨D, _, hskew⟩ := exists_fracFullNorm_skew_poisson_le d
  let C := max A (max B D)
  refine ⟨C, hA.trans_le (le_max_left ..), ?_⟩
  have hAC : A ≤ C := le_max_left ..
  have hBC : B ≤ C := (le_max_left B D).trans (le_max_right A _)
  have hDC : D ≤ C := (le_max_right B D).trans (le_max_right A _)
  intro z k L hL F φ v hF hφ hsemi hv
  refine ⟨(hpair z k L hL F φ v hF hφ hsemi hv).trans
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hAC) le_rfl) le_rfl),
    (hvalue z k F v hF hv).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hBC) le_rfl) le_rfl), ?_⟩
  intro K hK hs w hw M N
  refine (hskew z k L hL F v hF hv K hK hs w hw).trans (mul_le_mul' ?_ le_rfl)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDC (by positivity))

end AZCondensed.Necas
