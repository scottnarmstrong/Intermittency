module

public import QuenchedIntermittency.Lower.Cells.Main
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import QuenchedIntermittency.Lower.Bad.MomentTransfer
import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Genealogy.Descent.Average

/-! # Forced comparison on a retained cell

The bottom conditions and a normalized forcing budget give the local
moment lower bound in Step 4 of Theorem 3.1 (`05-lower.tex:40`). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The normalized error budget transfers (B1) to the actual gradient
on the far cells, then the four-fifths density estimate gives the moment
on the whole cell. The reference function has affine datum `ζ`. -/
theorem qilowC_cell_moment_of_one_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) (M : ABKModel d)
    (ω : ℤ → ShellField d) (e' ζ : Vec d) {p : ℝ} (hp : 1 ≤ p) {n l : ℤ}
    (hn : n + 5 ≤ l) (zQ uJ : Fin d → ℤ) {cw Cδ K2 : ℝ} (hcw : 0 < cw) (hK2 : 0 < K2)
    (hB1 : LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ) :
    let x := latticePt l zQ
    let W := cube x (l + 2)
    ∀ u v : H1Function W,
      v.grad =ᵐ[volume.restrict W] solutionGrad W (cube_isDomain x (l + 2))
        (coeffField M.nu (l + 2) ω)
        (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0 →
      (∀ j ∈ lowFarIndex l zQ uJ,
        ∃ (w : H1Function (lowWindow l j).carrier) (g : Vec d → Vec d),
          IsAdmissiblePair (lowWindow l j) (coeffField M.nu (l + 2) ω) w g ∧
          w.grad =ᵐ[volume.restrict (lowWindow l j).carrier] (u - v).grad ∧
          normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l j).carrier w.toFun g ≤
            ENNReal.ofReal (cw * vecNorm ζ / (4 * Real.sqrt d * K2))) →
      ENNReal.ofReal (4 / 5 * (cw * vecNorm ζ / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
          vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) := by
  intro x W u v hv hw
  let r := vecNorm ζ
  have hp0 : 0 < p := by linarith only [hp]
  rcases (vecNorm_nonneg ζ).eq_or_lt with hr | hr
  · have h : vecNorm ζ = 0 := hr.symm
    rw [h, mul_zero, zero_div, Real.zero_rpow hp0.ne', mul_zero, ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  let I := {z | latticePt n z ∈ lowFarRegion l zQ uJ}
  let J := lowCellsOf n l zQ
  have hJI : I ⊆ J := by
    change {z | latticePt n z ∈ lowFarRegion l zQ uJ} ⊆ J
    rw [qiwinlowA_farCells]
    exact Set.iUnion₂_subset fun j hj _ hz ↦ qiwinlowA_farCube_subset hj hz
  have hJfin : J.Finite := lowCellsOf_finite (by omega) zQ
  have hIfin : I.Finite := hJfin.subset hJI
  have hcard : 4 / 5 * (J.ncard : ℝ) ≤ I.ncard := by
    rw [show J.ncard = (cellIndex d n l).ncard from lowCellsOf_ncard (by omega) zQ]
    exact qiwinlowA_farCells_card hd (by omega) zQ uJ
  let e : Vec d := r⁻¹ • ζ
  have he : vecNorm e = 1 := by
    dsimp only [e]
    rw [TwoLevel.chain_vecNorm_smul, abs_of_pos (inv_pos.mpr hr), ← show r = vecNorm ζ from rfl,
      inv_mul_cancel₀ hr.ne']
  have hζ : ζ = r • e := by dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let S := structureFn M e' p (l + 2) n (by omega)
  let c := 3 / 4 * cw
  have hc : 0 < c := by dsimp [c]; positivity
  have hcopy : ENNReal.ofReal (c ^ p) * S ≤
      ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) x n p (lowFarRegion l zQ uJ) ω e) :=
    hB1 e he
  have hread :
      (cellAvg I fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z.1) n) v.grad) ^ p) =
        r ^ p * lowCellMoment M.nu_pos (l + 2) x n p (lowFarRegion l zQ uJ) ω e := by
    rw [← qilowB_far_moment_eq M ω hn zQ uJ ζ p v hv, lowCellMoment, lowCellMoment,
      ← gndesc_cellAvg_const_mul hIfin]
    congr 1
    funext z
    rw [hζ, matVecMul_smul, TwoLevel.chain_vecNorm_smul, abs_of_pos hr,
      Real.mul_rpow hr.le (vecNorm_nonneg _)]
  have href : ENNReal.ofReal ((c * r) ^ p) * S ≤ ENNReal.ofReal
      (cellAvg I fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z.1) n) v.grad) ^ p) := by
    rw [hread, Real.mul_rpow hc.le hr.le, mul_comm (c ^ p), ENNReal.ofReal_mul (by positivity), mul_assoc,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hcopy
  let N := cw * r / (4 * Real.sqrt d * K2)
  have hsq : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hbudget : cw * r / 2 + Real.sqrt d * K2 * N ≤ c * r := by
    apply le_of_eq
    dsimp [N, c]
    field_simp [hsq.ne', hK2.ne']
    ring
  have hfar := qilowB_bottomOne_transfer_forcing_of_one_le M ω e' hp hn zQ uJ (mul_pos hc hr)
    (show 0 ≤ cw * r / 2 by positivity) hK2.le hN hbudget hB2 u v hw href
  let F (z : Fin d → ℤ) := vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p
  have hF (z : Fin d → ℤ) : 0 ≤ F z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hpos : (0 : ℝ) < J.ncard := by exact_mod_cast lowCellsOf_ncard_pos (by omega : n ≤ l) zQ
  have hpos' : (0 : ℝ) < I.ncard := (mul_pos (by norm_num) hpos).trans_le hcard
  have havg : 4 / 5 * (cellAvg I fun z ↦ F z.1) ≤ cellAvg J fun z ↦ F z.1 := by
    simp only [cellAvg, finsum_set_coe_eq_finsum_mem (f := F), Nat.card_coe_set_eq]
    rw [show 4 / 5 * ((∑ᶠ z ∈ I, F z) / (I.ncard : ℝ)) =
      (4 / 5 * (∑ᶠ z ∈ I, F z)) / (I.ncard : ℝ) by ring]
    apply (div_le_div_iff₀ hpos' hpos).2
    have hsum : ∑ᶠ z ∈ I, F z ≤ ∑ᶠ z ∈ J, F z := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hIfin, finsum_mem_eq_finite_toFinset_sum _ hJfin]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hJI)
        (fun z _ _ ↦ hF z)
    calc
      _ = (4 / 5 * (J.ncard : ℝ)) * (∑ᶠ z ∈ I, F z) := by ring
      _ ≤ (I.ncard : ℝ) * (∑ᶠ z ∈ I, F z) :=
        mul_le_mul_of_nonneg_right hcard (finsum_nonneg fun z ↦ finsum_nonneg fun _ ↦ hF z)
      _ ≤ _ := by rw [mul_comm _ (I.ncard : ℝ)]; exact mul_le_mul_of_nonneg_left hsum hpos'.le
  change _ ≤ ENNReal.ofReal (cellAvg J fun z ↦ F z.1)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (4 / 5 : ℝ)), mul_assoc]
  refine (mul_le_mul' le_rfl hfar).trans ?_
  change ENNReal.ofReal (4 / 5) * ENNReal.ofReal (cellAvg I fun z ↦ F z.1) ≤ _
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  exact ENNReal.ofReal_le_ofReal havg

/-- The normalized error budget transfers (B1) to the actual gradient
on the far cells, then the four-fifths density estimate gives the moment
on the whole cell. The reference function has affine datum `ζ`. -/
theorem qilowC_cell_moment {d : ℕ} [NeZero d] (hd : 2 ≤ d) (M : ABKModel d)
    (ω : ℤ → ShellField d) (e' ζ : Vec d) {p : ℝ} (hp : 2 ≤ p) {n l : ℤ}
    (hn : n + 5 ≤ l) (zQ uJ : Fin d → ℤ) {cw Cδ K2 : ℝ} (hcw : 0 < cw) (hK2 : 0 < K2)
    (hB1 : LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ) :
    let x := latticePt l zQ
    let W := cube x (l + 2)
    ∀ u v : H1Function W,
      v.grad =ᵐ[volume.restrict W] solutionGrad W (cube_isDomain x (l + 2))
        (coeffField M.nu (l + 2) ω)
        (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0 →
      (∀ j ∈ lowFarIndex l zQ uJ,
        ∃ (w : H1Function (lowWindow l j).carrier) (g : Vec d → Vec d),
          IsAdmissiblePair (lowWindow l j) (coeffField M.nu (l + 2) ω) w g ∧
          w.grad =ᵐ[volume.restrict (lowWindow l j).carrier] (u - v).grad ∧
          normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l j).carrier w.toFun g ≤
            ENNReal.ofReal (cw * vecNorm ζ / (4 * Real.sqrt d * K2))) →
      ENNReal.ofReal (4 / 5 * (cw * vecNorm ζ / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
          vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) :=
  qilowC_cell_moment_of_one_le hd M ω e' ζ (by linarith only [hp]) hn zQ uJ hcw hK2 hB1 hB2

end QuenchedIntermittency
