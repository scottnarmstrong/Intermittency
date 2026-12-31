module

public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Equipartition.Variance
import IntermittentField.Equipartition.Dirichlet
import IntermittentField.Equipartition.Comparison
import IntermittentField.Frozen.eq_cubeMatrix_iff
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! The central-cell error is controlled by the whole-cube energy excess and the cell errors. -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02
open scoped ENNReal

namespace IntermittentField

/-- The pointwise central-cell bound, in a form linear in the error moments to be averaged. -/
theorem equi_central_error_le {d : ℕ} (hd : 2 ≤ d) (M : ABKModel d) (m : ℤ)
    (e : Vec d) (he : vecNorm e = 1) (ω : ℤ → ShellField d) (t : ℝ) (ht : 0 < t) :
    let I := cellIndex d (m - 2) m
    let r := sigmaBar M (m - 2) / sigmaBar M m
    let E := cubeError M m 0 m (1 / 32) ω
    let W := ∑ᶠ y : I,
      (Real.sqrt 2 * cubeError M m (latticePt (m - 2) y.1) (m - 2) (1 / 32) ω +
        2 * cubeError M m (latticePt (m - 2) y.1) (m - 2) (1 / 32) ω ^ 2)
    let K : ℝ := (9 : ℝ) ^ d
    |vecDot e (matVecMul (energyTensor M m (cube 0 (m - 2)) ω) e) - 1| ≤
      t + (K + 1 + K / t) * (4 * E + 4 * E ^ 2 + |r - 1| + W) := by
  classical
  intro I r E W K
  let := neZero_of_model M
  let l := m - 2
  let : Fintype I := (finite_cellIndex d l m).fintype
  let j : I := ⟨0, Proof.recurrence_zero_mem_cellIndex d l m⟩
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
  let Q (y : I) := cube (latticePt l y.1) l
  let D (y : I) := vecDot e (matVecMul (energyTensor M m (Q y) ω) e)
  let v (y : I) := volumeAverageVec (Q y) G
  let w (y : I) := Real.sqrt 2 * cubeError M m (latticePt l y.1) l (1 / 32) ω +
    2 * cubeError M m (latticePt l y.1) l (1 / 32) ω ^ 2
  have hW : W = ∑ y, w y := finsum_eq_sum_of_fintype _
  have hK : (Fintype.card I : ℝ) = K := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change ((cellIndex d l m).ncard : ℝ) = _
    rw [TwoLevel.ncard_cellIndex_eq_pow (by dsimp only [l]; omega)]
    norm_num [l, K, Nat.mul_comm d 2, pow_mul]
  have hQ (y : I) : Q y ⊆ U := by
    simpa only [Q, U, zero_add, latticePt] using
      (cube_cellPartition (show l ≤ m by dsimp only [l]; omega) (0 : Vec d)).2.1 y.1 y.2
  have hmean : ∑ y, v y = (Fintype.card I : ℝ) • e := by
    obtain ⟨F, _, hFg, _, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
      (cube_isDomain 0 m) a ha e
    have hG : MemVectorL2 U G := F.grad_memVectorL2.ae_eq hFg
    have : IsFiniteMeasure (volumeMeasureOn U) := (compare_cube_domain 0 m).1.isFiniteMeasure_restrict_volume
    ext i
    have hGi : IntegrableOn (fun p ↦ G p i) U :=
      (MemLp.eval hG i).integrable (by norm_num)
    have htile := volumeAverage_cube_eq_cellAvg (show l ≤ m by dsimp only [l]; omega) 0 hGi
    have htop : volumeAverage U (fun p ↦ G p i) = e i :=
      congrFun (equi_dirichlet_grad_mean M m ω e) i
    have hc : (Fintype.card I : ℝ) ≠ 0 := by
      have : Nonempty I := ⟨j⟩
      exact_mod_cast Fintype.card_pos.ne'
    rw [Pi.smul_apply, smul_eq_mul, ← htop, htile]
    simp only [Finset.sum_apply, cellAvg, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, zero_add, v, Q, volumeAverageVec, latticePt]
    rw [← mul_div_assoc]
    exact (mul_div_cancel_left₀ _ hc).symm
  have hDsum : ∑ y, D y =
      K * vecDot e (matVecMul (energyTensor M m (cube 0 m) ω) e) := by
    have htile := equi_cellAvg_energyTensor M m m l le_rfl (by dsimp only [l]; omega) ω e
    change cellAvg I (fun y ↦ D y) = _ at htile
    simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, hK] at htile
    exact ((div_eq_iff (by dsimp only [K]; positivity)).1 htile).trans (mul_comm _ _)
  have he0 (x : Vec d) (k : ℤ) : 0 ≤ cubeError M m x k (1 / 32) ω :=
    homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hw (y : I) : 0 ≤ w y := by dsimp only [w]; positivity [he0 (latticePt l y.1) l]
  have hE : 0 ≤ E := he0 0 m
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun y _ ↦ hw y
  have hwi (y : I) : w y ≤ W := hW ▸ Finset.single_le_sum (fun z _ ↦ hw z) (Finset.mem_univ y)
  have hr : 0 < r := div_pos (Annealed.sigmaBar M l).2 (Annealed.sigmaBar M m).2
  let θ := min 1 r / (1 + W)
  have hden : 0 < 1 + W := by linarith only [hW0]
  have hθ : 0 ≤ θ := div_nonneg (le_min zero_le_one hr.le) hden.le
  have hθ1 : θ ≤ 1 := (div_le_iff₀ hden).2 (by linarith only [min_le_left 1 r, hW0])
  have hθ' : 1 - θ ≤ |r - 1| + W := by
    have hmin : 1 - min 1 r ≤ |r - 1| := by
      rcases le_total r 1 with h | h
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring_nf
        exact le_rfl
      · rw [min_eq_left h, sub_self]
        exact abs_nonneg _
    have ht' : 1 - θ = (1 - min 1 r + W) / (1 + W) := by
      dsimp only [θ]
      field_simp
      ring
    rw [ht']
    exact (div_le_self (by linarith only [min_le_left 1 r, hW0]) (by linarith only [hW0])).trans
      (add_le_add hmin le_rfl)
  have hlocal (y : I) : θ * vecNorm (v y) ^ 2 ≤ D y := by
    have hb := equi_cubeMatrix_sq_le hd M m l _ (hQ y) ω e
    have hv := (eq_cubeMatrix_iff M.nu_pos m 0 (Q y) (cube_isDomain _ l) (hQ y) ω _).1 rfl e
    change matVecMul (cubeMatrix M.nu_pos m 0 (Q y) ω) e = v y at hv
    have hinv : sigmaBar M m / sigmaBar M l = r⁻¹ := by
      change _ = (sigmaBar M l / sigmaBar M m)⁻¹
      rw [inv_div]
    rw [hv, hinv] at hb
    have hb : vecNorm (v y) ^ 2 ≤ (1 + w y) * (r⁻¹ * D y) := by
      simpa only [w, D, ← add_assoc] using hb
    have hprod : θ * (1 + w y) ≤ r := by
      calc
        _ ≤ θ * (1 + W) := mul_le_mul_of_nonneg_left (add_le_add_right (hwi y) 1) hθ
        _ = min 1 r := div_mul_cancel₀ _ hden.ne'
        _ ≤ r := min_le_right _ _
    have hd0 : 0 ≤ D y := by
      have hh := (sq_nonneg (vecNorm (v y))).trans hb
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hh
        (by linarith only [hw y] : 0 < 1 + w y)) (inv_pos.mpr hr)
    calc
      _ ≤ θ * ((1 + w y) * (r⁻¹ * D y)) := mul_le_mul_of_nonneg_left hb hθ
      _ = (θ * (1 + w y)) * (r⁻¹ * D y) := by rw [mul_assoc]
      _ ≤ r * (r⁻¹ * D y) := mul_le_mul_of_nonneg_right hprod (mul_nonneg (inv_nonneg.mpr hr.le) hd0)
      _ = D y := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  let S := (∑ y, D y) - K * θ
  let L := 4 * E + 4 * E ^ 2 + |r - 1| + W
  have hVar : 0 ≤ S ∧ |D j - θ| ≤ S + 2 * Real.sqrt (θ * S) := by
    simpa only [hK, S] using equi_cell_abs_sub_le j v D e he hmean hθ hlocal
  have hbound : S ≤ K * L := by
    have htop := equi_energyTensor_top_le hd M m ω e he
    change _ ≤ (1 + 2 * E) ^ 2 at htop
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    rw [show S = K * (vecDot e (matVecMul (energyTensor M m U ω) e) - θ) by
      dsimp only [S, U]
      rw [hDsum, mul_sub]]
    apply mul_le_mul_of_nonneg_left _ hK0
    dsimp only [L, U]
    nlinarith only [htop, hθ']
  have hYoung : 2 * Real.sqrt (θ * S) ≤ t + K * L / t := by
    apply (le_of_mul_le_mul_right ?_ ht)
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
    have hS' := mul_le_of_le_one_left hVar.1 hθ1
    nlinarith only [sq_nonneg (Real.sqrt (θ * S) - t),
      Real.sq_sqrt (mul_nonneg hθ hVar.1), hS', hbound]
  have hj : Q j = cube (0 : Vec d) (m - 2) := by
    change cube (latticePt l (0 : Fin d → ℤ)) l = cube (0 : Vec d) l
    rw [show latticePt l (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]]
  rw [← hj]
  change |D j - 1| ≤ _
  calc
    _ ≤ |D j - θ| + |θ - 1| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (D j - θ) (θ - 1)
    _ ≤ S + 2 * Real.sqrt (θ * S) + (|r - 1| + W) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hθ1), neg_sub]
      exact add_le_add hVar.2 hθ'
    _ ≤ t + (K + 1 + K / t) * L := by
      have hW' : |r - 1| + W ≤ L := by
        dsimp only [L]
        linarith only [hE, sq_nonneg E]
      calc
        _ ≤ K * L + (t + K * L / t) + L := add_le_add (add_le_add hbound hYoung) hW'
        _ = _ := by ring

end IntermittentField
