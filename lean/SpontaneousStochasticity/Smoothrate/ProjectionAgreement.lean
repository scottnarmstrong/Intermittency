module

public import SpontaneousStochasticity.Smoothrate.Projection
public import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Besov.Poincare.Projection

/-! # Agreement of the orthogonal projection with the triadic cell averages -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open Interfaces.Smoothrate
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal BigOperators

private theorem centered_openCubeSet (d : ℕ) (M : ℕ+) :
    openCubeSet (originCube d (M : ℕ)) = openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)) :=
  (Cellpair.triadicCube_eq_cellpair_openCubeSet d M).symm

private theorem openCell_of_descendant {d : ℕ} (M : ℕ+) (ell : ℕ)
    {D : Homogenization.TriadicCube d} (hD : D ∈ descendantsAtDepth (originCube d (M : ℕ)) ell) :
    ∃ n : Fin d → Fin (3 ^ ell), operatorOpenCell M ell n = openCubeSet D := by
  let δ := operatorCellSide M ell
  let r := (3 : ℝ) ^ (M : ℕ)
  let N := (3 ^ ell : ℕ)
  let q := (N : ℤ) / 2
  have hn : (N : ℤ) = 2 * q + 1 := by
    have hodd : Odd N := (by decide : Odd (3 : ℕ)).pow
    have hmod : (N : ℤ) % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd
      exact_mod_cast (show N % 2 = 1 by omega)
    dsimp only [q]
    omega
  have hs : cubeScaleFactor D = δ := by
    dsimp only [δ, cubeScaleFactor, operatorCellSide]
    rw [scale_eq_sub_of_mem_descendantsAtDepth hD]
    rfl
  have hm : (N : ℝ) * δ = r := by
    simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using operatorCellSide_mul M ell
  have hsubset := openCubeSet_subset_of_mem_descendantsAtDepth hD
  rw [centered_openCubeSet d M, Ergodic.triadic_openCubeSet_eq_openCube D, hs] at hsubset
  have hδ := operatorCellSide_pos M ell
  have hcenter : triadicCubeShift D ∈ openCube (triadicCubeShift D) δ := by
    intro i _
    exact ⟨by linarith only [hδ], by linarith only [hδ]⟩
  have hmem := hsubset hcenter
  have hbounds (i : Fin d) : 0 ≤ D.index i + q ∧ D.index i + q < N := by
    have hi := hmem i (mem_univ i)
    change 0 - r / 2 < (D.index i : ℝ) * cubeScaleFactor D ∧
      (D.index i : ℝ) * cubeScaleFactor D < 0 + r / 2 at hi
    have hlow : -(N : ℝ) / 2 < (D.index i : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hδ.le
      rw [hs, ← hm] at hi
      linarith only [hi.1]
    have hhigh : (D.index i : ℝ) < (N : ℝ) / 2 := by
      apply lt_of_mul_lt_mul_right _ hδ.le
      rw [hs, ← hm] at hi
      linarith only [hi.2]
    have hlo : -(N : ℤ) < 2 * D.index i := by
      exact_mod_cast (show -(N : ℝ) < 2 * (D.index i : ℝ) by linarith only [hlow])
    have hhi : 2 * D.index i < (N : ℤ) := by
      exact_mod_cast (show 2 * (D.index i : ℝ) < (N : ℝ) by linarith only [hhigh])
    omega
  let n (i : Fin d) : Fin N :=
    ⟨(D.index i + q).toNat, by have := hbounds i; omega⟩
  refine ⟨n, ?_⟩
  rw [Ergodic.triadic_openCubeSet_eq_openCube D, hs]
  apply congrArg (fun z => openCube z δ)
  funext i
  have hcast : ((n i : ℕ) : ℤ) = D.index i + q :=
    Int.toNat_of_nonneg (hbounds i).1
  have hcastR : ((n i : ℕ) : ℝ) = (D.index i : ℝ) + (q : ℝ) := by exact_mod_cast hcast
  have hnR : (N : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hn
  change (((n i : ℕ) : ℝ) + 1 / 2) * δ - r / 2 = (D.index i : ℝ) * cubeScaleFactor D
  rw [hcastR, ← hm, hnR, hs]
  ring

private theorem smoothrate_indicator_coefficient {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell))
    (w : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :
    inner ℝ (operatorCellIndicator M ell n) w =
      ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ) * ∫ x in operatorOpenCell M ell n, w x := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
  let D := operatorOpenCell M ell n
  let c := ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)
  rw [MeasureTheory.L2.inner_def]
  have h :
      (fun x => inner ℝ ((operatorCellIndicator M ell n : Vec d → ℝ) x) (w x)) =ᵐ[volume.restrict Q]
        D.indicator (fun x => c * w x) := by
    filter_upwards [operatorCellIndicator_ae_eq M ell n] with x hx
    rw [Real.inner_apply, hx]
    by_cases hD : x ∈ D
    · rw [indicator_of_mem hD, indicator_of_mem hD, mul_comm]
    · rw [indicator_of_notMem hD, indicator_of_notMem hD, zero_mul]
  rw [integral_congr_ae h, integral_indicator (measurableSet_operatorOpenCell M ell n),
    Measure.restrict_restrict (measurableSet_operatorOpenCell M ell n),
    inter_eq_left.mpr (operatorOpenCell_subset M ell n), integral_const_mul]

private theorem smoothrate_projection_ae_sum {d : ℕ} (M : ℕ+) (ell : ℕ)
    (w : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :
    (smoothrateProjection d M ell w : Vec d → ℝ) =ᵐ[
      volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))]
      (fun x => ∑ n : Fin d → Fin (3 ^ ell), inner ℝ (operatorCellIndicator M ell n) w *
        (operatorOpenCell M ell n).indicator
          (fun _ => ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)) x) := by
  rw [smoothrateProjection_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (n : Fin d → Fin (3 ^ ell)) :
      ((inner ℝ (operatorCellIndicator M ell n) w • operatorCellIndicator M ell n : ScalarL2
        (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) : Vec d → ℝ) =ᵐ[
        volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))]
      (fun x => inner ℝ (operatorCellIndicator M ell n) w *
        (operatorOpenCell M ell n).indicator
          (fun _ => ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)) x) :=
    (Lp.coeFn_smul _ _).trans ((operatorCellIndicator_ae_eq M ell n).fun_comp
      (inner ℝ (operatorCellIndicator M ell n) w * ·))
  filter_upwards [ae_all_iff.2 h] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => hx n

/-- The orthogonal projection in the operator estimate is the same cell
averaging operator as the one in the fractional projection bound. -/
theorem smoothrate_projection_ae_eq_cubeProjection {d : ℕ} (M : ℕ+) (ell : ℕ)
    (w : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :
    (smoothrateProjection d M ell w : Vec d → ℝ) =ᵐ[
      volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))]
      cubeProjection (originCube d (M : ℕ)) ell
        (zeroExtend (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) w) := by
  classical
  let Q := originCube d (M : ℕ)
  let V := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
  let c := ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)
  let F := zeroExtend V w
  have htiling := Cellpair.ae_eq_openCubeSet_iUnion_cellpair_descendants Q ell
  have hV : openCubeSet Q = V := centered_openCubeSet d M
  have hcover := ae_restrict_of_ae (s := V) htiling
  filter_upwards [smoothrate_projection_ae_sum M ell w, hcover,
    ae_restrict_mem (μ := volume) (killed_openCube_domain (0 : Vec d) _).isOpen.measurableSet]
    with x hsum htil hx
  have hxd : x ∈ ⋃ D ∈ (descendantsAtDepth Q ell : Set (Homogenization.TriadicCube d)), openCubeSet D :=
    Eq.mp htil (hV.symm ▸ hx)
  obtain ⟨D, hxD⟩ := mem_iUnion.mp hxd
  obtain ⟨hD, hxD⟩ := mem_iUnion.mp hxD
  have hD' : D ∈ descendantsAtDepth Q ell := hD
  obtain ⟨n, hn⟩ := openCell_of_descendant M ell hD'
  have hxn : x ∈ operatorOpenCell M ell n := hn.symm ▸ hxD
  rw [hsum, Finset.sum_eq_single n]
  · rw [indicator_of_mem hxn, smoothrate_indicator_coefficient,
      cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth F hD' (openCubeSet_subset_cubeSet D hxD)]
    have hscale : cubeScaleFactor D = operatorCellSide M ell := by
      unfold cubeScaleFactor operatorCellSide
      rw [scale_eq_sub_of_mem_descendantsAtDepth hD']
      rfl
    have hmean : cubeAverage D F =
        ((operatorCellSide M ell) ^ d)⁻¹ * ∫ y in operatorOpenCell M ell n, w y := by
      change (cubeVolume D)⁻¹ * (∫ y in cubeSet D, F y) = _
      rw [cubeVolume_eq_scaleFactor_pow, hscale, setIntegral_cubeSet_eq_setIntegral_openCubeSet, ← hn]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_operatorOpenCell M ell n)]
        with y hy
      exact zeroExtend_of_mem w (operatorOpenCell_subset M ell n hy)
    rw [hmean]
    have hc : c * c = ((operatorCellSide M ell) ^ d)⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_add (pow_pos (operatorCellSide_pos M ell) _),
        show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [← hc]
    ring
  · intro b _ hbn
    rw [indicator_of_notMem ((disjoint_left.1 (operatorOpenCell_disjoint M ell hbn.symm)) hxn),
      mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end SpontaneousStochasticity.Smoothrate
