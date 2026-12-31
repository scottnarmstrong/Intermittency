module

public import QuenchedIntermittency.Lower.Bad.Region
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Data.Int.Interval

/-! # The discarded boundary layer

At most one layer of cells along each face is discarded in
`05-lower.tex:36`. Open cell faces can be ignored in volume estimates.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace QuenchedIntermittency

/-- The noninterior region of an aligned cube is covered, up to volume zero,
by at most `2 d 3^((d-1)s)` of its cells of depth `s`. -/
theorem qilowC_boundary_cells {d : ℕ} [NeZero d] (m' : ℤ) (s : ℕ) (y : Fin d → ℤ) :
    let r := m' - (s : ℤ)
    let U := cube (latticePt m' y) m'
    ∃ B : Finset (Fin d → ℤ), B.card ≤ 2 * d * 3 ^ ((d - 1) * s) ∧
      (∀ j ∈ B, latticePt r j ∈ U ∧ cube (latticePt r j) r ⊆ U) ∧
      ∀ᵐ x ∂volume, x ∈ U \ lowInteriorRegion U r → x ∈ ⋃ j ∈ B, cube (latticePt r j) r := by
  classical
  intro r U
  have hr : r ≤ m' := by dsimp [r]; omega
  let c := latticePt m' y
  let A := (3 : ℝ) ^ r
  let N : ℕ := 3 ^ s
  let K : ℤ := (N : ℤ) / 2
  have hA : 0 < A := zpow_pos three_pos _
  have hN : (N : ℤ) = 2 * K + 1 := by
    have hn : Odd (N : ℤ) := by
      change Odd (((3 ^ s : ℕ) : ℤ))
      push_cast
      exact (show Odd (3 : ℤ) by decide).pow
    obtain ⟨j, hj⟩ := hn
    dsimp [K]
    omega
  have hR : (3 : ℝ) ^ m' = A * N := by
    dsimp only [A, N, r]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ three_ne_zero]
    congr 1
    omega
  let J := cellIndex d r m'
  have hJ := finite_cellIndex_of_le (d := d) hr
  let F (i : Fin d) : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun a ↦ if a = i then {(-K), K} else Finset.Icc (-K) K
  let B₀ := hJ.toFinset ∩ Finset.univ.biUnion F
  let B := B₀.image (fun z ↦ z + IntermittentField.dcScale r m' y)
  have hc (z : Fin d → ℤ) :
      latticePt r (z + IntermittentField.dcScale r m' y) = c + latticePt r z := latticePt_add_lowShift hr z y
  have hcount (i : Fin d) : (F i).card ≤ 2 * N ^ (d - 1) := by
    dsimp only [F]
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hI : (Finset.Icc (-K) K).card = N := by
      rw [Int.card_Icc, show K + 1 - -K = (N : ℤ) by omega, Int.toNat_natCast]
    rw [Finset.prod_congr rfl (g := fun _ ↦ N) (fun j hj ↦ by
      simp only [Finset.ne_of_mem_erase hj, ite_false, hI])]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, ite_eq_left rfl]
    exact Nat.mul_le_mul_right _ ((Finset.card_insert_le ..).trans (by simp))
  refine ⟨B, ?_, ?_, ?_⟩
  · have hb : (Finset.univ.biUnion F).card ≤ d * (2 * N ^ (d - 1)) := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ i : Fin d, (F i).card ≤ ∑ _ : Fin d, 2 * N ^ (d - 1) :=
          Finset.sum_le_sum fun i _ ↦ hcount i
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_id]
    refine (Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_right).trans hb)).trans_eq ?_
    dsimp only [N]
    rw [← pow_mul]
    ring_nf
  · intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hj
    have hz' : z ∈ J := hJ.mem_toFinset.1 (Finset.mem_inter.1 hz).1
    rw [hc]
    exact ⟨TwoLevel.two_window_grid_centre_mem_iff.2 hz', (cube_cellPartition hr c).2.1 z hz'⟩
  · filter_upwards [(cube_cellPartition hr c).2.2] with x hx hx'
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hx.mp hx'.1)
    have hcoord (i : Fin d) : |z i| ≤ K := by
      have hh := mem_cube_iff_norm_sub_lt.1 ((TwoLevel.two_window_grid_centre_mem_iff (z := c)).2 hz)
      rw [add_sub_cancel_left, hR] at hh
      have hi := (norm_le_pi_norm (latticePt r z) i).trans_lt hh
      change ‖A * (z i : ℝ)‖ < _ at hi
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hA, mul_div_assoc] at hi
      have hi' := lt_of_mul_lt_mul_left hi hA.le
      rw [← Int.cast_abs] at hi'
      have hNr : (N : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast hN
      rw [hNr] at hi'
      have hc' : ((|z i| : ℤ) : ℝ) < ((K + 1 : ℤ) : ℝ) :=
        hi'.trans (by push_cast; linarith only [])
      exact Int.lt_add_one_iff.1 (by exact_mod_cast hc')
    by_cases hzB : z ∈ B₀
    · exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image.2 ⟨z, hzB, rfl⟩, hc z ▸ hxz⟩
    exfalso
    apply hx'.2
    have hint (i : Fin d) : |z i| ≤ K - 1 := by
      refine Int.le_sub_one_of_lt (lt_of_le_of_ne (hcoord i) ?_)
      intro he
      apply hzB
      refine Finset.mem_inter.2 ⟨hJ.mem_toFinset.2 hz, Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun a ↦ ?_⟩⟩
      by_cases ha : a = i
      · subst a
        simp only [ite_true, Finset.mem_insert, Finset.mem_singleton]
        rcases abs_choice (z i) with h | h <;> omega
      · simp only [ite_eq_right ha, Finset.mem_Icc]
        exact abs_le.1 (hcoord a)
    have hKR : (N : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast hN
    have hKn : 0 ≤ (K : ℝ) - 1 := by
      have h := (abs_nonneg (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)).trans
        (hint ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
      exact_mod_cast h
    have hzc : ‖latticePt r z‖ ≤ A * ((K : ℝ) - 1) := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA.le hKn)).2
      intro i
      change ‖A * (z i : ℝ)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hint i) hA.le
    refine Set.mem_iUnion.2 ⟨z + IntermittentField.dcScale r m' y, Set.mem_iUnion₂.2
      ⟨hc z ▸ TwoLevel.two_window_grid_centre_mem_iff.2 hz, ?_, hc z ▸ hxz⟩⟩
    intro w hw v hv
    by_contra! h
    have hwv : ‖v - w‖ < A := by simpa only [dist_comm w v, dist_eq_norm] using h
    have hwz := mem_cube_iff_norm_sub_lt.1 hw
    rw [hc] at hwz
    have h1 := norm_sub_le_norm_sub_add_norm_sub v w c
    have h2 := norm_sub_le_norm_sub_add_norm_sub w (c + latticePt r z) c
    rw [add_sub_cancel_left] at h2
    have hmem : v ∈ U := mem_cube_iff_norm_sub_lt.2 (by rw [hR, hKR]; linarith only [h1,h2,hwv,hwz,hzc])
    have hUopen : IsOpen U := (cube_isDomain c m').1
    have hvint : v ∈ interior U := hUopen.interior_eq.symm ▸ hmem
    exact Set.disjoint_left.1 disjoint_interior_frontier hvint hv

end QuenchedIntermittency
