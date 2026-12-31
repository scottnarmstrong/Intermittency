module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.CountGeo.Paths

public section

/-!
# Averages over the cells of a cube, in `[0, ∞]`

For `l ≤ k` the cells `x + 3^l y + □_l`, `y ∈ cellIndex d l k`, partition `x + □_k` up to a null set
(AZ's `cube_cellPartition`), so the average over `x + □_k` of any `f : ℝ^d → [0,∞]` is the average over
the cells of the averages over the cells (`lipeu_avg_cube_eq`).
-/

section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_volume_cube (x y : Vec d) (l : ℤ) : volume (cube x l) = volume (cube y l) := by
  simp only [cube, measure_vadd]

/-- The integral over `x + □_k` is the sum of the integrals over the cells. -/
theorem lipeu_lintegral_cube_eq_sum {l k : ℤ} (hk : l ≤ k) (x : Vec d) (f : Vec d → ℝ≥0∞)
    [Fintype (cellIndex d l k)] :
    ∫⁻ w in cube x k, f w =
      ∑ y : cellIndex d l k, ∫⁻ w in cube (x + (3 : ℝ) ^ l • fun i ↦ (y.1 i : ℝ)) l, f w := by
  obtain ⟨hdisj, -, hae⟩ := cube_cellPartition hk x
  let s : cellIndex d l k → Set (Vec d) := fun y ↦ cube (x + (3 : ℝ) ^ l • fun i ↦ (y.1 i : ℝ)) l
  have hm : ∀ y, MeasurableSet (s y) := fun y ↦ (isOpen_openCubeSet _).measurableSet.const_vadd _
  have h := lintegral_iUnion (μ := volume) hm (fun y z h ↦ hdisj y.2 z.2 (Subtype.coe_ne_coe.2 h)) f
  rw [setLIntegral_congr hae, Set.biUnion_eq_iUnion]
  exact h.trans (tsum_fintype _)

/-- The number of cells times the volume of a cell is the volume of the cube. -/
theorem lipeu_volume_cube_eq {l k : ℤ} (hk : l ≤ k) (x : Vec d) [Fintype (cellIndex d l k)] :
    volume (cube x k) = Fintype.card (cellIndex d l k) * volume (cube x l) := by
  have h := lipeu_lintegral_cube_eq_sum hk x (fun _ ↦ 1)
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul] at h
  rw [h, Finset.sum_congr rfl fun y _ ↦ lipeu_volume_cube (x + (3 : ℝ) ^ l • fun i ↦ (y.1 i : ℝ)) x l]
  simp

/-- **Average over the cells** (in `[0, ∞]`): `⨍_{x+□_k} f = avg_y ⨍_{cell y} f`. -/
theorem lipeu_avg_cube_eq [NeZero d] {l k : ℤ} (hk : l ≤ k) (x : Vec d) (f : Vec d → ℝ≥0∞)
    [Fintype (cellIndex d l k)] :
    (volume (cube x k))⁻¹ * ∫⁻ w in cube x k, f w =
      (Fintype.card (cellIndex d l k) : ℝ≥0∞)⁻¹ * ∑ y : cellIndex d l k,
        ((volume (cube (x + (3 : ℝ) ^ l • fun i ↦ (y.1 i : ℝ)) l))⁻¹ *
          ∫⁻ w in cube (x + (3 : ℝ) ^ l • fun i ↦ (y.1 i : ℝ)) l, f w) := by
  have hv0 : volume (cube x l) ≠ 0 := ((cube_isDomain x l).1.measure_pos volume (cube_isDomain x l).2.2).ne'
  have hv1 : volume (cube x l) ≠ ⊤ := (cube_isDomain x l).2.1.measure_lt_top.ne
  have hc0 : (Fintype.card (cellIndex d l k) : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (cellIndex d l k) := ⟨⟨0, by simp [cellIndex]; positivity⟩⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lipeu_volume_cube_eq hk x, lipeu_lintegral_cube_eq_sum hk x, ENNReal.mul_inv (Or.inl hc0)
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lipeu_volume_cube x (x + (3 : ℝ) ^ l • fun i ↦ (y.1 i : ℝ)) l]

end LagrangianIntermittency

end

/-!
# Geometry of the two-level cell decomposition (Theorem 3.13, Step 4)

For a cell centre `c = 3^n y ∈ □_{m-2}` the cube `c + □_{n+3}` lies in `□_m` (when `n + 6 ≤ m`), and
for `e ∈ □_n` the cube `c + e + □_{l+1}` lies in `c + □_{n+2}` (when `l ≤ n`).
-/

section

open MeasureTheory AnomalousScaling Homogenization

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_mem_cube_of_cellIndex {n k : ℤ} {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) :
    ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) ∈ cube (0 : Vec d) k := by
  simpa [cube, Set.mem_vadd_set_iff_neg_vadd_mem, cellIndex] using hy

theorem lipeu_geom_outer {n m : ℤ} (hnm : n + 6 ≤ m) {c : Vec d} (hc : c ∈ cube (0 : Vec d) (m - 2)) :
    cube c (n + 3) ⊆ cube (0 : Vec d) m := fun x hx ↦ by
  rw [mem_cube_iff_norm_sub_lt] at hc hx ⊢
  have h1 : (3 : ℝ) ^ (n + 3) ≤ (3 : ℝ) ^ (m - 3) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have h3 : (3 : ℝ) ^ (m - 1) = 3 * (3 : ℝ) ^ (m - 2) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have h4 : (3 : ℝ) ^ (m - 2) = 3 * (3 : ℝ) ^ (m - 3) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have h5 : (0 : ℝ) < (3 : ℝ) ^ (m - 3) := by positivity
  have h6 := norm_sub_le_norm_sub_add_norm_sub x c 0
  linarith

theorem lipeu_geom_inner {l n : ℤ} (hln : l ≤ n) {c e : Vec d} (he : e ∈ cube (0 : Vec d) n) :
    cube (c + e) (l + 1) ⊆ cube c (n + 2) := fun x hx ↦ by
  rw [mem_cube_iff_norm_sub_lt] at he hx ⊢
  have h1 : (3 : ℝ) ^ (l + 1) ≤ (3 : ℝ) ^ (n + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have h3 : (3 : ℝ) ^ (n + 2) = 9 * (3 : ℝ) ^ n := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; norm_num; ring
  have h5 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have h6 := norm_sub_le_norm_sub_add_norm_sub x (c + e) c
  have h7 : ‖c + e - c‖ = ‖e - 0‖ := by simp
  linarith

end LagrangianIntermittency

end

/-!
# Two-level cell averages (Theorem 3.13, Step 4)

The average over `□_k` of `f : ℝ^d → [0,∞]` is the average over the cells `3^n y + □_n`,
`y ∈ cellIndex d n k`, of the averages over the subcells `3^n y + 3^l w + □_l`,
`w ∈ cellIndex d l n`; a bound on every subcell average passes to the whole average.
-/

section

open MeasureTheory AnomalousScaling Homogenization
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_avg_two_level [NeZero d] {l n k : ℤ} (hln : l ≤ n) (hnk : n ≤ k)
    [Fintype (cellIndex d n k)] [Fintype (cellIndex d l n)] (f : Vec d → ℝ≥0∞)
    (B : cellIndex d n k → cellIndex d l n → ℝ≥0∞)
    (hB : ∀ (y : cellIndex d n k) (w : cellIndex d l n),
      (volume (cube (((0 : Vec d) + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) +
          (3 : ℝ) ^ l • fun i ↦ (w.1 i : ℝ)) l))⁻¹ *
        ∫⁻ x in cube (((0 : Vec d) + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) +
          (3 : ℝ) ^ l • fun i ↦ (w.1 i : ℝ)) l, f x ≤ B y w) :
    (volume (cube (0 : Vec d) k))⁻¹ * ∫⁻ x in cube (0 : Vec d) k, f x ≤
      (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ y : cellIndex d n k,
        ((Fintype.card (cellIndex d l n) : ℝ≥0∞)⁻¹ * ∑ w : cellIndex d l n, B y w) := by
  rw [lipeu_avg_cube_eq hnk 0 f]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [lipeu_avg_cube_eq hln ((0 : Vec d) + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) f]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun w _ ↦ hB y w)

/-- A pointwise bound on a set of finite positive volume bounds the `p`-th power average. -/
theorem lipeu_avg_pow_le {S : Set (Vec d)} (h0 : volume S ≠ 0) (hT : volume S ≠ ⊤) {g : Vec d → ℝ}
    {B p : ℝ} (hp : 0 ≤ p) (hg : ∀ x, 0 ≤ g x) (h : ∀ᵐ x ∂volume.restrict S, g x ≤ B) :
    (volume S)⁻¹ * ∫⁻ x in S, ENNReal.ofReal (g x ^ p) ≤ ENNReal.ofReal (B ^ p) := by
  have h1 : ∫⁻ x in S, ENNReal.ofReal (g x ^ p) ≤ ∫⁻ _ in S, ENNReal.ofReal (B ^ p) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg x) hx hp)
  refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm (ENNReal.ofReal _), ← mul_assoc,
    ENNReal.inv_mul_cancel h0 hT, one_mul]

end LagrangianIntermittency

end
