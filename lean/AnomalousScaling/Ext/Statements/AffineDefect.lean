module

public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Weighted.Basic.Affine
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest

/-!
# The defect of a window is bounded

AZ, Lemma 8.3(b) (`l.wt.basic`, `sections/08-weighted.tex:53-64`): the clause `χ_V(a) ≤ √d`, from
the pointwise bound `|F - ℓ_ξ| ≤ √d 3^l |ξ|` of the maximum principle.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- **AZ Lemma 8.3(b), the defect**: `χ_V(a) ≤ √d` for every window `V` and every field `a`. (If `a`
is not bounded and elliptic on the window, there is no affine solution and the defect is zero.) -/
theorem defectObservable_le_sqrt [NeZero d] (V : Window d) (a : CoeffField d) :
    defectObservable V a ≤ ENNReal.ofReal √d := by
  refine iSup_le fun ha ↦ iSup₂_le fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
  have hdom := rotCube_isDomain V.rot.2 V.centre V.scale
  have h := Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_le_of_ae_abs_le
    (hdom.1.measure_pos volume hdom.2.2) hdom.2.1.measure_lt_top.ne (by positivity)
    (Lp.memLp _) (ae_abs_solutionZeroTrace_le V ha ξ)
  rw [hξ, mul_one] at h
  calc
    _ ≤ (3 : ℝ) ^ (-V.scale) * (√d * (3 : ℝ) ^ V.scale) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = √d := by rw [mul_left_comm, ← zpow_add₀ three_ne_zero, neg_add_cancel, zpow_zero, mul_one]

end AnomalousScaling.Weighted
