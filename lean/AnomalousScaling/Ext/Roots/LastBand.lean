module

public import AnomalousScaling.Root.ChainCount.LastBand
public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Frozen.Defs.residueScale
public import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilityGrid
public import Homogenization.Geometry.CubeMetric
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Shared.Subdivision
import Homogenization.Geometry.OverlapCube
import Algsuperdiff.Section4.Support.ErrorAtoms

/-! # The chain through a last-band site

The centres are the triadic addresses of the terminal site, at the scales
two below the respective window scales (AZ Lemma 7.4(d), 07:162–167).
-/

public section

open Homogenization
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Pointwise

namespace AnomalousScaling.Root

private theorem lastBand_centre_eq {d : ℕ} (Q : TriadicCube d) :
    cubeCenter Q = (3 : ℝ) ^ Q.scale • fun i ↦ (Q.index i : ℝ) := by
  ext i
  simp only [cubeCenter, cubeScaleFactor, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem lastBand_openCube_eq {d : ℕ} (Q : TriadicCube d) :
    openCubeSet Q = cube (cubeCenter Q) Q.scale := by
  rw [lastBand_centre_eq, openCubeSet_eq_cube]

private theorem lastBand_open_subset {d : ℕ} {Q P : TriadicCube d} {y : Vec d}
    (h : Q.scale ≤ P.scale) (hQ : y ∈ cubeSet Q) (hP : y ∈ cubeSet P) :
    openCubeSet Q ⊆ openCubeSet P := by
  rw [← ScalarOverlap.interior_cubeSet_eq_openCubeSet, ← ScalarOverlap.interior_cubeSet_eq_openCubeSet]
  exact interior_mono (cubeSet_subset_of_le_of_mem_of_mem h hQ hP)

private theorem lastBand_address_centre {d : ℕ} {s : ℤ} {y : Vec d}
    (hy : ∃ z : Fin d → ℤ, y = (3 : ℝ) ^ s • fun i ↦ (z i : ℝ)) :
    cubeCenter (cubeAt s y) = y := by
  obtain ⟨z, rfl⟩ := hy
  let Q : TriadicCube d := ⟨s, z⟩
  have he := lastBand_centre_eq Q
  have hy : (3 : ℝ) ^ s • (fun i ↦ (z i : ℝ)) ∈ cubeSet Q :=
    he ▸ Homogenization.openCubeSet_subset_cubeSet Q
      (Algsuperdiff.Section4.Support.cubeCenter_mem_openCubeSet Q)
  rw [← show Q = cubeAt s _ from eq_cubeAt_of_mem_cubeSet hy]
  exact he

/-- The window of prescribed scale through a terminal site, using the common rotation. -/
@[expose] noncomputable def lastBandWindow {d : ℕ} (V : Window d) (y : Vec d) (s : ℤ) : Window d :=
  ⟨V.rot, cubeCenter (cubeAt (s - 2) y), s, ⟨(cubeAt (s - 2) y).index, by
    ext i
    simp only [cubeCenter, cubeScaleFactor, cubeAt_scale, Pi.smul_apply, smul_eq_mul, mul_comm]⟩⟩

private theorem lastBand_window_ext {d : ℕ} {U V : Window d}
    (hr : U.rot = V.rot) (hy : U.centre = V.centre) (hl : U.scale = V.scale) : U = V := by
  cases U
  cases V
  congr

private theorem lastBand_window_eq_of_mem {d : ℕ} (V U : Window d) {y : Vec d}
    (hr : U.rot = V.rot) (hy : y ∈ cube U.centre (U.scale - 2)) :
    U = lastBandWindow V y U.scale := by
  obtain ⟨z, hz⟩ := U.centre_mem
  let Q : TriadicCube d := ⟨U.scale - 2, z⟩
  have hc : cubeCenter Q = U.centre := (lastBand_centre_eq Q).trans hz.symm
  have hm : y ∈ cubeSet Q := Homogenization.openCubeSet_subset_cubeSet Q
    (by rwa [lastBand_openCube_eq, hc])
  have he : Q = cubeAt (U.scale - 2) y := eq_cubeAt_of_mem_cubeSet hm
  exact lastBand_window_ext hr (hc.symm.trans (congrArg cubeCenter he)) rfl

/-- The chain from the top window to a site in the last band is unique. The
marked scales are the terminal scale together with the positive residue steps. -/
theorem existsUnique_lastBand_chain {d h Nstar b : ℕ} {n l : ℤ} (r : Fin h) (hb : 1 ≤ b)
    (V : Window d) (hV : V.scale = residueScale n h r b)
    (hl : l = residueScale n h r 0 ∨ l = n + 2)
    (hspan : V.scale - l ≤ (Nstar : ℤ) * h)
    (y : Vec d) (hy : ∃ z : Fin d → ℤ, y = (3 : ℝ) ^ (l - 2) • fun i ↦ (z i : ℝ))
    (hmem : y ∈ cube V.centre (V.scale - 2)) :
    let m := residueScale n h r
    let T := insert l ((Finset.Icc 1 b).image fun j : ℕ ↦ m j)
    let L := fun k : Fin (b + 1) ↦ if k.val < b then m ((b : ℤ) - k.val) else l
    (m 1 - l = h ∨ m 1 - l = (h : ℤ) + r.val) ∧
      ∃! W : Fin (b + 1) → Window d, W 0 = V ∧ (W (Fin.last b)).centre = y ∧
        (∀ k, (W k).rot = V.rot) ∧ (∀ k, (W k).scale = L k) ∧
        IsWindowChain h Nstar T b (fun k ↦ (W k).scale) (fun k ↦ (W k).centre) := by
  classical
  intro m T L
  have hbase : l ≤ m 0 := by
    rcases hl with he | he
    · exact he.le
    · simp [he, m, residueScale]
  refine ⟨?_, ?_⟩
  · rcases hl with h | h
    · left
      simp only [h, m, residueScale, zero_mul, one_mul, add_zero, add_sub_cancel_left]
    · right
      simp only [h, m, residueScale, one_mul]
      omega
  have hgap (j k : Fin (b + 1)) (hjk : j < k) : (h : ℤ) ≤ L j - L k := by
    have hjk' : j.val < k.val := hjk
    have hj : j.val < b := by omega
    change (h : ℤ) ≤ (if j.val < b then m ((b : ℤ) - j.val) else l) - L k
    rw [ite_eq_left hj]
    by_cases hk : k.val < b
    · have hmul := mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ k.val - (j.val : ℤ) by omega) (Nat.cast_nonneg h)
      change (h : ℤ) ≤ m ((b : ℤ) - j.val) -
        (if k.val < b then m ((b : ℤ) - k.val) else l)
      rw [ite_eq_left hk]
      simp only [m, residueScale] at *
      linarith only [hmul]
    · have hmul := mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ (b : ℤ) - j.val by omega) (Nat.cast_nonneg h)
      change (h : ℤ) ≤ m ((b : ℤ) - j.val) - (if k.val < b then m ((b : ℤ) - k.val) else l)
      rw [ite_eq_right hk]
      simp only [m, residueScale, zero_mul, add_zero, one_mul] at hbase hmul ⊢
      omega
  have htop : L 0 = V.scale := by simp [L, m, Nat.zero_lt_of_lt hb, hV]
  have hlast : L (Fin.last b) = l := by simp [L]
  have hT (s : ℤ) : s ∈ T ↔ ∃ k : Fin (b + 1), L k = s := by
    constructor
    · intro hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨Fin.last b, hlast⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.1 hj
      refine ⟨⟨b - j, by omega⟩, ?_⟩
      have he : (b : ℤ) - ((b - j : ℕ) : ℤ) = j := by omega
      simp only [L, show b - j < b by omega, ite_true, he]
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val < b
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨b - k.val,
          Finset.mem_Icc.2 ⟨by omega, Nat.sub_le ..⟩, ?_⟩)
        simp only [L, hk, ite_true, Nat.cast_sub hk.le]
      · simp [T, L, hk]
  let W (k : Fin (b + 1)) := lastBandWindow V y (L k)
  let Q (k : Fin (b + 1)) := cubeAt (L k - 2) y
  refine ⟨W, ⟨?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩, ?_⟩
  · rw [show W 0 = lastBandWindow V y V.scale by change lastBandWindow V y (L 0) = _; rw [htop]]
    exact (lastBand_window_eq_of_mem V V rfl hmem).symm
  · change cubeCenter (cubeAt (L (Fin.last b) - 2) y) = y
    rw [hlast]
    exact lastBand_address_centre hy
  · refine ⟨hb, ?_, fun k ↦ (hT _).2 ⟨k, rfl⟩, ?_, ?_, fun k ↦ (W k).centre_mem, ?_⟩
    · intro s hs t ht hst
      obtain ⟨j, rfl⟩ := (hT s).1 hs
      obtain ⟨k, rfl⟩ := (hT t).1 ht
      rcases lt_or_gt_of_ne (fun he ↦ hst (congrArg L he)) with hjk | hjk
      · exact (hgap _ _ hjk).trans (le_abs_self _)
      · rw [abs_sub_comm]
        exact (hgap _ _ hjk).trans (le_abs_self _)
    · intro k
      exact hgap _ _ (Fin.castSucc_lt_succ)
    · change L 0 - L (Fin.last b) ≤ _
      rwa [htop, hlast]
    · intro k
      change cubeCenter (Q k.succ) ∈ cube (cubeCenter (Q k.castSucc)) (Q k.castSucc).scale
      rw [← lastBand_openCube_eq]
      have h := hgap k.castSucc k.succ Fin.castSucc_lt_succ
      have hle : (Q k.succ).scale ≤ (Q k.castSucc).scale := by
        change L k.succ - 2 ≤ L k.castSucc - 2
        omega
      exact lastBand_open_subset hle (mem_cubeSet_cubeAt (L k.succ - 2) y)
        (mem_cubeSet_cubeAt (L k.castSucc - 2) y)
        (Algsuperdiff.Section4.Support.cubeCenter_mem_openCubeSet (Q k.succ))
  · rintro U ⟨-, hUy, hUr, hUl, hUc⟩
    have hUm (k : Fin (b + 1)) : y ∈ cube (U k).centre ((U k).scale - 2) := by
      induction k using Fin.reverseInduction with
      | last =>
        rw [← hUy]
        exact rootNear_mem_cube_iff.2 fun i ↦ by
          rw [sub_self, abs_zero]
          positivity
      | cast k ih =>
        obtain ⟨z, hz⟩ := (U k.succ).centre_mem
        obtain ⟨w, hw⟩ := (U k.castSucc).centre_mem
        let P : TriadicCube d := ⟨(U k.succ).scale - 2, z⟩
        let R : TriadicCube d := ⟨(U k.castSucc).scale - 2, w⟩
        have hP : openCubeSet P = cube (U k.succ).centre ((U k.succ).scale - 2) :=
          (openCubeSet_eq_cube P).trans (congrArg (fun c ↦ cube c ((U k.succ).scale - 2)) hz.symm)
        have hR : openCubeSet R = cube (U k.castSucc).centre ((U k.castSucc).scale - 2) :=
          (openCubeSet_eq_cube R).trans (congrArg (fun c ↦ cube c ((U k.castSucc).scale - 2)) hw.symm)
        rw [← hR]
        have hle : P.scale ≤ R.scale := by
          have H : (h : ℤ) ≤ (U k.castSucc).scale - (U k.succ).scale := hUc.2.2.2.1 k
          change (U k.succ).scale - 2 ≤ (U k.castSucc).scale - 2
          omega
        have hcenter : cubeCenter P = (U k.succ).centre := (lastBand_centre_eq P).trans hz.symm
        have hp : (U k.succ).centre ∈ openCubeSet P :=
          hcenter ▸ Algsuperdiff.Section4.Support.cubeCenter_mem_openCubeSet P
        have hm : (U k.succ).centre ∈ cube (U k.castSucc).centre ((U k.castSucc).scale - 2) :=
          hUc.2.2.2.2.2.2 k
        exact lastBand_open_subset hle (Homogenization.openCubeSet_subset_cubeSet P hp)
          (Homogenization.openCubeSet_subset_cubeSet R (hR.symm ▸ hm)) (hP.symm ▸ ih)
    funext k
    rw [lastBand_window_eq_of_mem V (U k) (hUr k) (hUm k), hUl k]

end AnomalousScaling.Root
