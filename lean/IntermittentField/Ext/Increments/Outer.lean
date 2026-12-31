module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Genealogy.Descent.Average
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Oscillation.Main
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Exponents.Quenched.Cells

/-! The annealed outer-cube Frobenius moment used for the uniform increment upper bound. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

private theorem inc_outer_cellAvg_le {d : ℕ} [NeZero d] {N : ℤ} (hN : 2 ≤ N)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    cellAvg (cellIndex d (-N) (-1)) (fun y ↦ f y) ≤ (3 : ℝ) ^ d *
      ∑ᶠ y ∈ {y ∈ cellIndex d (-N) 0 |
        (cube (latticePt (-N) y) (-N) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
        (3 : ℝ) ^ (-(N * d : ℤ)) * f y := by
  let S := cellIndex d (-N) (-1)
  let T := {y ∈ cellIndex d (-N) 0 |
    (cube (latticePt (-N) y) (-N) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty}
  have hS : S.Finite := finite_cellIndex d _ _
  have hT : T.Finite := exosc_finite_cells N
  have hsub : S ⊆ T := by
    intro y hy
    refine ⟨quenched_cellIndex_mono (by norm_num) hy, latticePt (-N) y, ?_, ?_⟩
    · rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
      positivity
    · have h := (ivcells_mem_cellIndex.mp hy)
      rw [mem_cube_iff_norm_sub_lt, sub_zero] at h
      rw [Metric.mem_ball, dist_zero_right]
      norm_num at h
      linarith
  have hcard : (S.ncard : ℝ)⁻¹ = (3 : ℝ) ^ d * (3 : ℝ) ^ (-(N * d : ℤ)) := by
    dsimp [S]
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega), Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -1 - -N)]
    ring
  change cellAvg S (fun y ↦ f y) ≤ _ * ∑ᶠ y ∈ T, _
  rw [quenched_cellAvg_eq hS f, div_eq_inv_mul, hcard,
    finsum_mem_eq_finite_toFinset_sum _ hT, ← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun y hy ↦ hT.mem_toFinset.2 (hsub (hS.mem_toFinset.1 hy))) (fun y _ _ ↦ hf y)

/-- The normalized Frobenius moments in the cube at scale -1 are controlled by the interior bound. -/
theorem inc_outer_frob_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ N : ℤ, ∀ hN : 2 ≤ N,
        let B (ω : ℤ → ShellField d) := cellAvg (cellIndex d (-N) (-1)) fun y ↦
          MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ p
        AEMeasurable B M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (B ω) ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p N hN := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γf, crg, hγf, hcrg, HF⟩ := exosc_fixed d hd cstar hcstar κ hκ
  obtain ⟨γm, hγm, HM⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨min γf γm, crg, lt_min hγf hγm, hcrg, fun γ hγ hle p hp hp' ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := HF γ hγ (hle.trans (min_le_left _ _)) p hp hp'
  let A : ℝ := (3 : ℝ) ^ d * ((d : ℝ) ^ 2) ^ (p / 2 - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * ((d : ℝ) ^ 2 * C), by positivity, fun M hM hrot e' he' N hN ↦ ?_⟩
  let μ := M.P.toMeasure
  let S := cellIndex d (-N) (-1)
  let B (y : Fin d → ℤ) (ω : ℤ → ShellField d) := inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω
  let Y (j : Fin d × Fin d) (ω : ℤ → ShellField d) :=
    ∑ y ∈ (exosc_finite_cells N).toFinset,
      (3 : ℝ) ^ (-(N * d : ℤ)) * vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) ^ p
  have hM' := HM γ hγ (hle.trans (min_le_right _ _)) M hM hrot (m := 0) (-N)
  have hp0 : 0 ≤ p := by linarith
  have hY0 (j) (ω) : 0 ≤ Y j ω := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zpow_nonneg (by norm_num) _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
  have hY (j) : AEMeasurable (Y j) μ := by
    refine Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_
    have hc : Continuous (fun B : Mat d ↦ vecNorm (matVecMul B (Pi.single j.2 1))) := by
      unfold vecNorm matVecMul
      fun_prop
    exact hM' y (exosc_cell_subset hN ((exosc_finite_cells N).mem_toFinset.1 hy).2) _
      (continuous_const.mul (hc.rpow_const fun _ ↦ Or.inr hp0))
  constructor
  · refine gndesc_aemeasurable_cellAvg (finite_cellIndex d _ _) fun y ↦ ?_
    have hsub := (quenched_cells_subset (by omega : -N ≤ -1) y.property).trans
      (compare_cube_mono (0 : Vec d) (by norm_num : (-1 : ℤ) ≤ 0))
    exact hM' y hsub _ (exconv_continuous_frobNorm_rpow hp0)
  have hpoint (ω) : cellAvg S (fun y ↦ MatrixChaos.frobNorm (B y ω) ^ p) ≤
      A * ∑ j : Fin d × Fin d, Y j ω := by
    let D := ((d : ℝ) ^ 2) ^ (p / 2 - 1)
    have hB (y) : MatrixChaos.frobNorm (B y ω) ^ p ≤
        D * ∑ j : Fin d × Fin d, vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) ^ p := by
      refine (MatrixChaos.frobNorm_rpow_le_sum hp _).trans ?_
      gcongr with j
      simpa [matVecMul, Pi.single_apply] using
        (compare_abs_le_vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) j.1)
    refine (gndesc_cellAvg_mono (finite_cellIndex d _ _) fun y ↦ hB y).trans ?_
    rw [gndesc_cellAvg_const_mul (finite_cellIndex d _ _), gndesc_cellAvg_sum (finite_cellIndex d _ _)]
    calc
      _ ≤ D * ∑ j : Fin d × Fin d, (3 : ℝ) ^ d * Y j ω := by
        gcongr with j
        simpa only [Y, finsum_mem_eq_finite_toFinset_sum _ (exosc_finite_cells N)] using
          inc_outer_cellAvg_le hN (fun y ↦ vecNorm (matVecMul (B y ω) (Pi.single j.2 1)) ^ p)
            (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [A, D]; ring
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpoint ω)).trans ?_
  simp_rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hY0 j _]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ fun j _ ↦ (hY j).ennreal_ofReal]
  calc
    _ ≤ ENNReal.ofReal A * ∑ _ : Fin d × Fin d,
        (ENNReal.ofReal C * inviscidStructureFn M e' p N hN) := by
      gcongr with j
      simpa only [Y, B, finsum_mem_eq_finite_toFinset_sum _ (exosc_finite_cells N)] using
        HC M hM hrot e' (Pi.single j.2 1) he' (bkrem_vecNorm_single _) N hN
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod]
      simp only [Fintype.card_fin, ← pow_two]
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg d)]
      simp only [ENNReal.ofReal_natCast, Nat.cast_pow]
      ac_rfl

end IntermittentField
