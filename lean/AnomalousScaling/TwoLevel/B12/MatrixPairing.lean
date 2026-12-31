module

public import AnomalousScaling.TwoLevel.B12.ShellResponse
import AnomalousScaling.TwoLevel.B12.Duality
import AnomalousScaling.TwoLevel.B12.ShellCentering

/-!
# Matrices of dipole pairings

Each row uses the dipole for one coordinate of the affine slope. The
columns use the forcing induced by each coordinate of the boundary slope.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The matrix of spatial pairings against one shell. -/
@[expose] noncomputable def twoLevelDipolePairing (U : Set (Vec d))
    (g : Fin d → Vec d → Vec d) (j : ShellField d) (F : Fin d → Vec d → Vec d) : Mat d :=
  fun i l ↦ ∫ x in U, vecDot (g i x) (matVecMul (j x) (F l x))

/-- Joint measurability of the dipole pairing in the shell and forcing parameter. -/
theorem measurable_twoLevelDipolePairing {α : Type*} [MeasurableSpace α] {U : Set (Vec d)}
    {g : Fin d → Vec d → Vec d} (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U))
    (F : Fin d → α × Vec d → Vec d) (hF : ∀ l, Measurable (F l)) :
    Measurable fun p : α × ShellField d ↦
      twoLevelDipolePairing U g p.2 (fun l x ↦ F l (p.1, x)) := by
  exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦
    measurable_twoLevel_shell_pairing (hg i) (hF l)

/-- Negating the shell negates each dipole pairing. -/
theorem twoLevelDipolePairing_negate {U : Set (Vec d)} (g : Fin d → Vec d → Vec d)
    (j : ShellField d) (F : Fin d → Vec d → Vec d) :
    twoLevelDipolePairing U g (ShellField.negate j) F = -twoLevelDipolePairing U g j F := by
  ext i l
  simp only [twoLevelDipolePairing, Matrix.neg_apply, ShellField.negate_apply, neg_matVecMul,
    ← neg_one_smul ℝ (matVecMul _ _), vecDot_smul_right, neg_one_mul, integral_neg]

end AnomalousScaling.TwoLevel
