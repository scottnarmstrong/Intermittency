module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# Response of a stopped cube outside the graded patch

The exterior contribution in Step 2 of the modified-field estimate (AZ, §12, lines 333–335).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.LocalStability.Whitney

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem modified_exterior_eq {ν σ : ℝ} (σbar : ℤ → ℝ)
    (W' Q : Set (Vec d)) (hQ : MeasurableSet Q) (L' L m : ℤ) (ω : ℤ → ShellField d)
    (H : Mat d) (hout : Disjoint Q (patch W' L')) :
    coarseJ Q (fun y ↦ patchCoeffFine ν σbar W' L' L m ω y - H) σ =
      coarseJ Q (fun y ↦ coeffField ν m ω y - H) σ := by
  apply coarseJ_congr_ae _ σ
  filter_upwards [ae_restrict_mem hQ] with y hy
  have hn : ¬ (Algsuperdiff.Section3.Cutoff.LowerTailGood ω ∧ y ∈ patch W' L') :=
    fun h ↦ Set.disjoint_left.mp hout hy h.2
  simp only [patchCoeffFine, patchCoeff, ite_eq_right hn, add_sub_cancel]

/-- On an exterior subcube the centred modified field has the response bound of AZ 12:335.
Taking the two cutoffs equal gives the coarse field. -/
theorem modified_coarseJ_exterior_le [NeZero d] {ν σ : ℝ} (hσ : 0 < σ)
    (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' L m : ℤ) {l k : ℤ} (hk : k ≤ l) (x : Vec d)
    (ω : ℤ → ShellField d) (H : Mat d) {Q : Set (Vec d)}
    (hQ : Q ∈ triadicSubcubes (1 : Mat d) x l k)
    (hout : Disjoint Q (patch W' L'))
    (ha : IsUniformlyElliptic (cube x l) (fun y ↦ coeffField ν m ω y - H)) :
    coarseJ Q (fun y ↦ patchCoeffFine ν σbar W' L' L m ω y - H) σ ≤
      (1 - (3 : ℝ) ^ (-1 / 32 : ℝ))⁻¹ * (3 : ℝ) ^ (((l - k : ℤ) : ℝ) / 32) *
        homogErrorS (1 / 64) (1 : Mat d) x l (fun y ↦ coeffField ν m ω y - H) σ ^ 2 := by
  let a : CoeffField d := fun y ↦ coeffField ν m ω y - H
  obtain ⟨z, hz, rfl⟩ := hQ
  let y := x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)
  let P := rotCube (1 : Mat d) y k
  change Disjoint P (patch W' L') at hout
  have hPm : MeasurableSet P := by
    rw [show P = rotCube (1 : Mat d) y k from rfl, compare_rotCube_one, cube,
      TwoLevel.azDipole_cube_eq_ball]
    exact Metric.isOpen_ball.measurableSet
  change coarseJ P _ σ ≤ _
  rw [modified_exterior_eq σbar W' P hPm L' L m ω H hout]
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha' : IsUniformlyElliptic (rotCube (1 : Mat d) x l) a := by
    rwa [compare_rotCube_one]
  have hP := perturb_elliptic_restrict ha' (perturb_subcube_subset (1 : Mat d) x hk hz)
  have he : coarseJ P a σ ≤ _ := (coarseJ_le_homogErrorS_sq hR hP
    (s := 1 / 64) (by norm_num) hσ).trans
    (perturb_subcube_error_sq_le hR hk hz ha' (s := 1 / 64) (by norm_num) hσ)
  have hpow : 0 < (3 : ℝ) ^ (-1 / 32 : ℝ) := by positivity
  have hw : 0 < 1 - (3 : ℝ) ^ (-1 / 32 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hw' : 1 ≤ (1 - (3 : ℝ) ^ (-1 / 32 : ℝ))⁻¹ :=
    (one_le_inv₀ hw).2 (by linarith only [hpow])
  rw [show 2 * (1 / 64 : ℝ) * ((l - k : ℤ) : ℝ) = ((l - k : ℤ) : ℝ) / 32 by ring] at he
  exact he.trans ((mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hw') (sq_nonneg _)))

end AnomalousScaling.LocalStability
