module

public import QuenchedIntermittency.Lower.Cells.Main
public import AnomalousScaling.Frozen.Defs.cubeAverage
import QuenchedIntermittency.Window.Lower.Main.Local
import QuenchedIntermittency.Window.Lower.Main.Average
import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Whitney
import IntermittentField.Frozen.eq_cubeMatrix_iff

/-! # Transfer of the far-cell moment

The last comparison in `sections/05-lower.tex:34` uses the finite-average Minkowski inequality and
(e.low.cells).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem qilowB_far_subcube {n l : ℤ} (hn : n + 5 ≤ l) (zQ uJ : Fin d → ℤ)
    {z : Fin d → ℤ} (hz : z ∈ {y | latticePt n y ∈ lowFarRegion l zQ uJ}) :
    cube (latticePt n z) n ⊆ cube (latticePt l zQ) (l + 2) := by
  rw [qiwinlowA_farCells] at hz
  obtain ⟨j, hj, hjz⟩ := Set.mem_iUnion₂.1 hz
  rw [lowCellsOf_eq_image (show n ≤ l - 5 by omega)] at hjz
  obtain ⟨k, hk, hzk⟩ := hjz
  rw [← hzk, latticePt_add_lowShift (show n ≤ l - 5 by omega)]
  exact (cube_add_cell_subset _ (by omega) hk).trans
    ((qiwinlowA_farCube_subset hj).trans (by simpa only [add_sub_cancel_right] using cube_sub_two_subset (latticePt l zQ) (l + 2)))

variable [NeZero d]

/-- Transfer a far-cell moment lower bound between two functions on the same
window, allowing an inhomogeneous comparison on each far window. The loss
in the root bound is at most `√d * K2 * N`. -/
theorem qilowB_bottomOne_transfer_forcing_of_one_le (M : ABKModel d) (ω : ℤ → ShellField d)
    (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) {n l : ℤ} (hn : n + 5 ≤ l)
    (zQ uJ : Fin d → ℤ) {c c' Cδ K2 N : ℝ} (hc : 0 < c) (hc' : 0 ≤ c')
    (hK2 : 0 ≤ K2) (hN : 0 ≤ N) (hsmall : c' + Real.sqrt d * K2 * N ≤ c)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ)
    (u v : H1Function (cube (latticePt l zQ) (l + 2)))
    (hw : ∀ j ∈ lowFarIndex l zQ uJ,
      ∃ (w : H1Function (lowWindow l j).carrier) (g : Vec d → Vec d),
        IsAdmissiblePair (lowWindow l j) (coeffField M.nu (l + 2) ω) w g ∧
        w.grad =ᵐ[volume.restrict (lowWindow l j).carrier] (u - v).grad ∧
        normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l j).carrier w.toFun g ≤
          ENNReal.ofReal N) :
    let I := {z | latticePt n z ∈ lowFarRegion l zQ uJ}
    let S := structureFn M e' p (l + 2) n (by omega)
    ENNReal.ofReal (c ^ p) * S ≤ ENNReal.ofReal
      (cellAvg I fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z) n) v.grad) ^ p) →
    ENNReal.ofReal (c' ^ p) * S ≤ ENNReal.ofReal
      (cellAvg I fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) := by
  intro I S hB1'
  have hI : I.Finite := by
    change {z | latticePt n z ∈ lowFarRegion l zQ uJ}.Finite
    rw [qiwinlowA_farCells]
    exact (qiwinlowA_far_finite l zQ uJ).biUnion fun j _ ↦ lowCellsOf_finite (by omega) j
  let : Fintype I := hI.fintype
  let U := cube (latticePt l zQ) (l + 2)
  let Q (z : I) := cube (latticePt n z.1) n
  let A (z : I) := vecNorm (volumeAverageVec (Q z) u.grad)
  let B (z : I) := vecNorm (volumeAverageVec (Q z) v.grad)
  let D (z : I) := vecNorm (volumeAverageVec (Q z) (u - v).grad)
  let YA := cellAvg I (fun z ↦ A z ^ p)
  let YB := cellAvg I (fun z ↦ B z ^ p)
  let YD := cellAvg I (fun z ↦ D z ^ p)
  have htri : YB ^ (1 / p) ≤ YA ^ (1 / p) + YD ^ (1 / p) := by
    have hpoint (z : I) : B z ≤ A z + D z :=
      Window.qiwinlowB_cell_minkowski (qilowB_far_subcube hn zQ uJ z.2) (Set.Subset.rfl : U ⊆ U) u v
    have hp0 : 0 < p := by linarith
    have hinv (r : ℝ) (hr : 0 ≤ r) : (r ^ p) ^ (1 / p) = r := by
      rw [← Real.rpow_mul hr, mul_one_div_cancel hp0.ne', Real.rpow_one]
    simpa only [YA, YB, YD, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using
      Window.qiwinlowB_average_rpow_le hp (fun z ↦ B z ^ p)
        (fun z ↦ A z ^ p) (fun z ↦ D z ^ p)
        (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
        (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (fun z ↦ by
          rw [hinv _ (vecNorm_nonneg _), hinv _ (vecNorm_nonneg _), hinv _ (vecNorm_nonneg _)]
          exact hpoint z)
  have hp0 : 0 < p := by linarith
  have hSt : S ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc p)).ne'] at hB1'
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hB1')
  have hD₁ := lowCells_avg_le_of_pos M ω e' hp0 hn Cδ K2 zQ uJ hB2 (u - v).grad (ENNReal.ofReal N) hw
  change ENNReal.ofReal YD ≤ _ at hD₁
  rw [ENNReal.ofReal_rpow_of_nonneg hN hp0.le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (Real.sqrt_nonneg _) hK2,
    ← Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) hK2) hN] at hD₁
  have hnon (f : I → ℝ) (hf : ∀ z, 0 ≤ f z) : 0 ≤ cellAvg I f :=
    div_nonneg (finsum_nonneg hf) (Nat.cast_nonneg _)
  have hYA : 0 ≤ YA := hnon _ fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hYB : 0 ≤ YB := hnon _ fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hYD : 0 ≤ YD := hnon _ fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hroot {c : ℝ} (hc : 0 ≤ c) :
      ((c ^ p * S.toReal) ^ (1 / p)) = c * S.toReal ^ (1 / p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) ENNReal.toReal_nonneg, ← Real.rpow_mul hc,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hBroot : c * S.toReal ^ (1 / p) ≤ YB ^ (1 / p) := by
    have h := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt)
      ENNReal.ofReal_ne_top).2 hB1'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _),
      ENNReal.toReal_ofReal hYB] at h
    simpa only [hroot hc.le] using Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hc.le _) ENNReal.toReal_nonneg) h (by positivity : 0 ≤ 1 / p)
  have hDroot : (YD ^ (1 / p)) ≤ (Real.sqrt d * K2 * N) * S.toReal ^ (1 / p) := by
    have hr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt)).2 hD₁
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hYD,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt d * K2 * N) ^ p)] at hr
    refine (Real.rpow_le_rpow hYD hr (by positivity)).trans ?_
    rw [hroot (by positivity)]
  have ha : c' * S.toReal ^ (1 / p) ≤ YA ^ (1 / p) := by
    have h := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ S.toReal ^ (1 / p) by positivity)
    rw [add_mul] at h
    linarith only [h, hBroot, hDroot, htri]
  have ha' := Real.rpow_le_rpow (by positivity : 0 ≤ c' * S.toReal ^ (1 / p)) ha hp0.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.rpow_mul hYA,
    one_div_mul_cancel hp0.ne', Real.rpow_one] at ha'
  calc
    _ = ENNReal.ofReal (c' ^ p) * ENNReal.ofReal S.toReal := by rw [ENNReal.ofReal_toReal hSt]
    _ = ENNReal.ofReal (c' ^ p * S.toReal) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ha'


/-- Transfer a far-cell moment lower bound between two functions on the same
window, allowing an inhomogeneous comparison on each far window. The loss
in the root bound is at most `√d * K2 * N`. -/
theorem qilowB_bottomOne_transfer_forcing (M : ABKModel d) (ω : ℤ → ShellField d)
    (e' : Vec d) {p : ℝ} (hp : 2 ≤ p) {n l : ℤ} (hn : n + 5 ≤ l)
    (zQ uJ : Fin d → ℤ) {c c' Cδ K2 N : ℝ} (hc : 0 < c) (hc' : 0 ≤ c')
    (hK2 : 0 ≤ K2) (hN : 0 ≤ N) (hsmall : c' + Real.sqrt d * K2 * N ≤ c)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ)
    (u v : H1Function (cube (latticePt l zQ) (l + 2)))
    (hw : ∀ j ∈ lowFarIndex l zQ uJ,
      ∃ (w : H1Function (lowWindow l j).carrier) (g : Vec d → Vec d),
        IsAdmissiblePair (lowWindow l j) (coeffField M.nu (l + 2) ω) w g ∧
        w.grad =ᵐ[volume.restrict (lowWindow l j).carrier] (u - v).grad ∧
        normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l j).carrier w.toFun g ≤
          ENNReal.ofReal N) :
    let I := {z | latticePt n z ∈ lowFarRegion l zQ uJ}
    let S := structureFn M e' p (l + 2) n (by omega)
    ENNReal.ofReal (c ^ p) * S ≤ ENNReal.ofReal
      (cellAvg I fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z) n) v.grad) ^ p) →
    ENNReal.ofReal (c' ^ p) * S ≤ ENNReal.ofReal
      (cellAvg I fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) :=
  qilowB_bottomOne_transfer_forcing_of_one_le M ω e' (by linarith only [hp]) hn zQ uJ hc hc'
    hK2 hN hsmall hB2 u v hw

/-- The far-cell average of the gradient of an affine-data solution is
the moment of the corresponding cell matrices applied to the datum. -/
theorem qilowB_far_moment_eq (M : ABKModel d) (ω : ℤ → ShellField d)
    {n l : ℤ} (hn : n + 5 ≤ l) (zQ uJ : Fin d → ℤ) (ζ : Vec d) (p : ℝ) :
    let x := latticePt l zQ
    let U := cube x (l + 2)
    ∀ w : H1Function U, w.grad =ᵐ[volume.restrict U] solutionGrad U (cube_isDomain x (l + 2))
      (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0 →
    lowCellMoment M.nu_pos (l + 2) x n p (lowFarRegion l zQ uJ) ω ζ =
      cellAvg {z | latticePt n z ∈ lowFarRegion l zQ uJ} (fun z ↦
        vecNorm (volumeAverageVec (cube (latticePt n z.1) n) w.grad) ^ p) := by
  intro x U w hw
  unfold lowCellMoment
  congr 1
  funext z
  have hsub := qilowB_far_subcube hn zQ uJ z.2
  rw [(eq_cubeMatrix_iff M.nu_pos (l + 2) x _ (cube_isDomain _ _) hsub ω _).1 rfl ζ,
    AnomalousScaling.cubeAverage, lowCells_avgVec_congr (ae_restrict_of_ae_restrict_of_subset hsub hw.symm)]

/-- The far-cell moment of the original field retains three quarters of
the root lower bound for the copy if the normalized error is small enough. -/
theorem qilowB_bottomOne_transfer_of_one_le (M : ABKModel d) {ω η : ℤ → ShellField d}
    (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) {n l : ℤ} (hn : n + 5 ≤ l)
    (zQ uJ : Fin d → ℤ) {cw Cδ K2 N : ℝ} (hcw : 0 < cw) (hK2 : 0 ≤ K2)
    (hN : 0 ≤ N) (hsmall : Real.sqrt d * K2 * N ≤ cw / 4)
    (hB1 : LowBottomOne M η e' p n cw l (by omega) zQ uJ)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ) :
    let x := latticePt l zQ
    let U := cube x (l + 2)
    let sol (θ : ℤ → ShellField d) (ζ : Vec d) := solutionGrad U (cube_isDomain x (l + 2))
      (coeffField M.nu (l + 2) θ)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) θ (cube_isDomain x (l + 2)).2.1) ζ 0
    (∀ ζ : Vec d, vecNorm ζ = 1 →
      ∃ u v : H1Function U,
        u.grad =ᵐ[volume.restrict U] sol ω ζ ∧ v.grad =ᵐ[volume.restrict U] sol η ζ ∧
        ∀ j ∈ lowFarIndex l zQ uJ, ∃ w : H1Function (lowWindow l j).carrier,
          IsAdmissiblePair (lowWindow l j) (coeffField M.nu (l + 2) ω) w 0 ∧
          w.grad =ᵐ[volume.restrict (lowWindow l j).carrier] (u - v).grad ∧
          normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l j).carrier w.toFun 0 ≤
            ENNReal.ofReal N) →
    LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ := by
  intro x U sol H ζ hζ
  obtain ⟨u, v, hu, hv, hw⟩ := H ζ hζ
  have hcopy := hB1 ζ hζ
  change _ ≤ ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) x n p
    (lowFarRegion l zQ uJ) η ζ) at hcopy
  rw [qilowB_far_moment_eq M η hn zQ uJ ζ p v hv] at hcopy
  change _ ≤ ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) x n p
    (lowFarRegion l zQ uJ) ω ζ)
  rw [qilowB_far_moment_eq M ω hn zQ uJ ζ p u hu]
  exact qilowB_bottomOne_transfer_forcing_of_one_le M ω e' hp hn zQ uJ hcw (by positivity)
    hK2 hN (by linarith only [hsmall]) hB2 u v (fun j hj ↦ by
      obtain ⟨w, hw₁, hw₂, hw₃⟩ := hw j hj
      exact ⟨w, 0, hw₁, hw₂, hw₃⟩) hcopy

/-- The far-cell moment of the original field retains three quarters of
the root lower bound for the copy if the normalized error is small enough. -/
theorem qilowB_bottomOne_transfer (M : ABKModel d) {ω η : ℤ → ShellField d}
    (e' : Vec d) {p : ℝ} (hp : 2 ≤ p) {n l : ℤ} (hn : n + 5 ≤ l)
    (zQ uJ : Fin d → ℤ) {cw Cδ K2 N : ℝ} (hcw : 0 < cw) (hK2 : 0 ≤ K2)
    (hN : 0 ≤ N) (hsmall : Real.sqrt d * K2 * N ≤ cw / 4)
    (hB1 : LowBottomOne M η e' p n cw l (by omega) zQ uJ)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ) :
    let x := latticePt l zQ
    let U := cube x (l + 2)
    let sol (θ : ℤ → ShellField d) (ζ : Vec d) := solutionGrad U (cube_isDomain x (l + 2))
      (coeffField M.nu (l + 2) θ)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) θ (cube_isDomain x (l + 2)).2.1) ζ 0
    (∀ ζ : Vec d, vecNorm ζ = 1 →
      ∃ u v : H1Function U,
        u.grad =ᵐ[volume.restrict U] sol ω ζ ∧ v.grad =ᵐ[volume.restrict U] sol η ζ ∧
        ∀ j ∈ lowFarIndex l zQ uJ, ∃ w : H1Function (lowWindow l j).carrier,
          IsAdmissiblePair (lowWindow l j) (coeffField M.nu (l + 2) ω) w 0 ∧
          w.grad =ᵐ[volume.restrict (lowWindow l j).carrier] (u - v).grad ∧
          normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l j).carrier w.toFun 0 ≤
            ENNReal.ofReal N) →
    LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ :=
  qilowB_bottomOne_transfer_of_one_le M e' (by linarith only [hp]) hn zQ uJ hcw hK2 hN hsmall hB1 hB2

end QuenchedIntermittency
