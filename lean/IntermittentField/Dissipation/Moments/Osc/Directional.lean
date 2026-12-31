module

public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Dissipation.Moments.Osc.Ancestors

/-! # Directional moments on ancestor cells -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The directional gradient average on an ancestor is measurable in the shells. -/
theorem osc_measurable_ancestor_norm {d : ℕ} (M : ABKModel d) (e : Vec d)
    {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m)
    (y : cellIndex d n (m - 2)) :
    haveI := neZero_of_model M
    Measurable fun ω ↦ vecNorm (cubeAverage M.nu_pos m 0 ω
      (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) e) := by
  let := neZero_of_model M
  have hm : SecondOrder.soCentre n m y = 0 :=
    SecondOrder.soCentre_eq (by omega) (fun _ ↦ dvd_zero _) (by simpa only [sub_zero] using y.2)
  have hz := SecondOrder.soCentre_sub_mem (d := d) (by omega : n + 2 ≤ k + 2) hkm y.1
  rw [hm] at hz
  obtain ⟨hQ, hsub, _⟩ := subcube_subset_cube (by omega : k ≤ k + 2) hkm hz
  rw [TwoLevel.latticePt_zero] at hsub
  refine Fresh.Vector.continuous_euclideanVecNorm.measurable.comp (Measurable.of_eval fun i ↦ ?_)
  exact measurable_cubeAverage_of M.nu_pos m 0
    (fun z _ a b ↦ (measurable_apply_entry z a b).comp (measurable_coeffField M.nu m)) hQ hsub e i

/-- The ancestor moment is bounded by the structure function using the directional comparison. -/
theorem osc_ancestor_moment_le {d : ℕ} (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) (e : Vec d) (he : vecNorm e = 1)
    {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p) :
    haveI := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      vecNorm (cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) e) ^ p) ∂M.P.toMeasure) ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn M e p m k hkm := by
  let := neZero_of_model M
  let B (y : cellIndex d k (m - 2)) := cellMatrix M.nu_pos hkm
    (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2)
  let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ matrixFrobeniusNorm (B y ω) ^ p) ∂M.P.toMeasure
  let X := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p) ∂M.P.toMeasure
  have hxz : X ≤ Z := (columns_signedPerm_moment_bounds hd hcstar M hM hRot hkm hp e he).2.1
  have hzy : ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * Z ≤ structureFn M e p m k hkm :=
    (columns_signedPerm_moment_bounds hd hcstar M hM hRot hkm hp e he).2.2.1
  have hB (y : cellIndex d k (m - 2)) (ω : ℤ → ShellField d) :
      matVecMul (B y ω) e = cubeAverage M.nu_pos m 0 ω (cube (latticePt k y) k) e := by
    have h := (eq_cellMatrix_iff M.nu_pos hkm (z := 0) (z' := y.1)
      (by simpa only [sub_zero] using y.2) ω (B y ω)).mp rfl e
    change matVecMul (B y ω) e = cubeAverage M.nu_pos m (latticePt k (0 : Fin d → ℤ))
      ω (cube (latticePt k y) k) e at h
    simpa only [TwoLevel.latticePt_zero] using h
  have havg (ω : ℤ → ShellField d) :
      (cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) e) ^ p) =
      cellAvg (cellIndex d k (m - 2)) (fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p) := by
    simp_rw [hB]
    exact osc_cellAvg_ancestor hnk (by omega : k ≤ m - 2)
      (fun x : Vec d ↦ vecNorm (cubeAverage M.nu_pos m 0 ω (cube x k) e) ^ p)
  simp_rw [havg]
  change X ≤ _
  refine hxz.trans ?_
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcancel : ENNReal.ofReal ((d : ℝ) ^ (p / 2)) *
      ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdpos.le _), ← Real.rpow_add hdpos,
      show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  simpa only [← mul_assoc, hcancel, one_mul] using
    mul_le_mul' (le_refl (ENNReal.ofReal ((d : ℝ) ^ (p / 2)))) hzy

end IntermittentField
