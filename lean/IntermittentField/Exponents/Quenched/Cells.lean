module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Exponents.Oscillation.Sum.Sum
public import IntermittentField.Exponents.Second.Pass2.Integrate
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.Order
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cells.Structure

/-!
# Cells of `𝒞_n(□_k)`: sums, covers and positive semidefinite vector measures (08:300-304).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Steps 3-4: sums over cells (08:300-303) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal

variable {d : ℕ}

theorem quenched_cellAvg_eq {S : Set (Fin d → ℤ)} (hS : S.Finite) (f : (Fin d → ℤ) → ℝ) :
    cellAvg S (fun y ↦ f y) = (∑ y ∈ hS.toFinset, f y) / (S.ncard : ℝ) := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_coe_set_eq]
  congr 1
  exact (Finset.sum_subtype hS.toFinset (fun x ↦ hS.mem_toFinset) f).symm

theorem quenched_cellIndex_mono {n k k' : ℤ} (h : k ≤ k') : cellIndex d n k ⊆ cellIndex d n k' := by
  intro z hz
  rw [ivcells_mem_cellIndex] at hz ⊢
  exact TwoLevel.chainA_cube_subset _ h hz

/-- The cells of `𝒞_n(□_k)` are disjoint measurable cubes of `□_0`. -/
theorem quenched_cells_disjoint {n k : ℤ} (hn : n ≤ k) :
    (cellIndex d n k).PairwiseDisjoint (fun y ↦ cube (latticePt n y) n) := by
  simpa [latticePt] using (cube_cellPartition hn (0 : Vec d)).1

theorem quenched_cells_subset {n k : ℤ} (hn : n ≤ k) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) :
    cube (latticePt n y) n ⊆ cube 0 k := by
  simpa [latticePt] using (cube_cellPartition hn (0 : Vec d)).2.1 y hy

/-- `∑_Q ξ·𝓜(Q)ξ ≤ ξ·𝓜(D)ξ` for disjoint measurable `Q ⊆ D` and positive semidefinite `𝓜`. -/
theorem quenched_energy_sum (μ : VectorMeasure (Vec d) (Mat d)) (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef)
    {s : Finset (Fin d → ℤ)} {Q : (Fin d → ℤ) → Set (Vec d)} (hdisj : Set.PairwiseDisjoint (↑s) Q)
    (hm : ∀ y ∈ s, MeasurableSet (Q y)) {D : Set (Vec d)} (hD : MeasurableSet D) (hsub : ∀ y ∈ s, Q y ⊆ D)
    (ξ : Vec d) : ∑ y ∈ s, vecDot ξ (matVecMul (μ (Q y)) ξ) ≤ vecDot ξ (matVecMul (μ D) ξ) := by
  have hA : MeasurableSet (⋃ y ∈ s, Q y) := Finset.measurableSet_biUnion s hm
  have h1 := VectorMeasure.of_biUnion_finset (v := μ) hdisj hm
  have h2 := VectorMeasure.of_add_of_sdiff (v := μ) hA hD (Set.iUnion₂_subset hsub)
  have h3 := extwo_quad_nonneg (hpsd _ (hD.diff hA)) ξ
  have e : ∑ y ∈ s, vecDot ξ (matVecMul (μ (Q y)) ξ) = vecDot ξ (matVecMul (μ (⋃ y ∈ s, Q y)) ξ) := by
    rw [h1]
    simp only [vecDot, matVecMul, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  have e2 : vecDot ξ (matVecMul (μ D) ξ) = vecDot ξ (matVecMul (μ (⋃ y ∈ s, Q y)) ξ) +
      vecDot ξ (matVecMul (μ (D \ ⋃ y ∈ s, Q y)) ξ) := by
    rw [← h2]
    simp only [vecDot, matVecMul, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  linarith

end

section
/-! ### Quenched exponents, Step 4: the cells meeting `□_k` are the cells of `𝒞_n(□_k)` (08:300-304) -/
open MeasureTheory Homogenization AnomalousScaling

theorem quenched_cell_meets {d : ℕ} {n k : ℤ} (hnk : n ≤ k) {y : Fin d → ℤ}
    (h : (cube (latticePt n y) n ∩ cube (0 : Vec d) k).Nonempty) : y ∈ cellIndex d n k := by
  obtain ⟨x, hx1, hx2⟩ := h
  rw [ivcells_mem_cellIndex, mem_cube_iff_norm_sub_lt, sub_zero]
  rw [mem_cube_iff_norm_sub_lt] at hx1 hx2
  rw [sub_zero] at hx2
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k = n + t := ⟨(k - n).toNat, by omega⟩
  have h3 : (3 : ℝ) ^ k = 3 ^ n * 3 ^ t := by rw [ht, zpow_add₀ (by norm_num), zpow_natCast]
  have hn0 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  rw [pi_norm_lt_iff (by positivity)]
  intro a
  have e1 : |x a - latticePt n y a| < 3 ^ n / 2 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - latticePt n y) a) hx1
  have e2 : |x a| < 3 ^ k / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x a) hx2
  have e3 : latticePt n y a = 3 ^ n * (y a : ℝ) := by simp [latticePt]
  have e4 : 3 ^ n * (2 * |(y a : ℝ)|) < 3 ^ n * (3 ^ t + 1) := by
    have : |latticePt n y a| ≤ |x a| + |x a - latticePt n y a| := by
      have := abs_sub_le (0 : ℝ) (x a) (latticePt n y a)
      simpa [abs_sub_comm] using this
    have e9 : |latticePt n y a| = 3 ^ n * |(y a : ℝ)| := by rw [e3, abs_mul, abs_of_pos hn0]
    rw [h3] at e2
    nlinarith
  have e5 : 2 * |(y a : ℝ)| < 3 ^ t + 1 := lt_of_mul_lt_mul_left e4 hn0.le
  have e6 : 2 * |y a| < 3 ^ t + 1 := by exact_mod_cast e5
  have hodd : Odd ((3 : ℤ) ^ t) := Odd.pow (by decide)
  obtain ⟨m, hm⟩ := hodd
  have e7 : 2 * |y a| < 3 ^ t := by
    rcases abs_cases (y a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at e6 ⊢ <;> omega
  have e8 : 2 * |(y a : ℝ)| < 3 ^ t := by exact_mod_cast e7
  rw [Real.norm_eq_abs, e3, abs_mul, abs_of_pos hn0, h3]
  nlinarith

end

section
/-! ### Quenched exponents, Step 4: compact sets inside `U` and the cells meeting them (08:303-304) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open scoped ENNReal

variable {d : ℕ}

theorem quenched_exists_ball {m : Measure (Vec d)} [IsFiniteMeasure m] {R : ℝ} (hR : 0 < R)
    (hm : 0 < m (ball 0 R)) : ∃ r : ℝ, r < R ∧ 0 < m (ball 0 r) := by
  set A : ℕ → Set (Vec d) := fun n ↦ ball 0 (R * (1 - 1 / ((n : ℝ) + 2))) with hA
  have hmono : Monotone A := fun a b hab ↦ ball_subset_ball (by
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : a + 2 ≤ b + 2))
    nlinarith)
  have hU : (⋃ n, A n) = ball 0 R := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n ↦ ball_subset_ball ?_) fun x hx ↦ ?_
    · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    · rw [mem_ball_zero_iff] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (R - ‖x‖) / R by
        have : 0 < R - ‖x‖ := by linarith
        positivity)
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      rw [hA, mem_ball_zero_iff]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / ((n : ℝ) + 2) < (R - ‖x‖) / R := h1.trans_lt hn
      rw [lt_div_iff₀ hR] at h2
      nlinarith
  have := (tendsto_measure_iUnion_atTop (μ := m) hmono)
  rw [hU] at this
  obtain ⟨n, hn⟩ := (this.eventually (lt_mem_nhds hm)).exists
  refine ⟨R * (1 - 1 / ((n : ℝ) + 2)), ?_, hn⟩
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  nlinarith

/-- Every point is within `3^n/2` of some point `3^n y` of the lattice. -/
theorem quenched_round (x : Vec d) (n : ℤ) : ∃ y : Fin d → ℤ, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2 := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  refine ⟨fun a ↦ ⌊x a / 3 ^ n + 1 / 2⌋, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_⟩
  have h1 := Int.floor_le (x a / 3 ^ n + 1 / 2)
  have h2 := Int.lt_floor_add_one (x a / 3 ^ n + 1 / 2)
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.sub_apply, latticePt, Pi.smul_apply, smul_eq_mul]
  have e : x a = 3 ^ n * (x a / 3 ^ n) := by field_simp
  constructor <;> nlinarith

theorem quenched_cover {m : Measure (Vec d)} {r : ℝ} (n : ℤ) (s : Finset (Fin d → ℤ))
    (hs : ∀ y, (∃ x ∈ ball (0 : Vec d) r, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2) → y ∈ s)
    (hfr : ∀ y ∈ s, m (frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) = 0) :
    m (ball 0 r) ≤ ∑ y ∈ s, m (cube (latticePt n y) n) := by
  have h3 : (0 : ℝ) < 3 ^ n / 2 := by positivity
  have hcov : ball (0 : Vec d) r ⊆ ⋃ y ∈ s, (ball (latticePt n y) ((3 : ℝ) ^ n / 2) ∪
      frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) := by
    intro x hx
    obtain ⟨y, hy⟩ := quenched_round x n
    refine Set.mem_biUnion (hs y ⟨x, hx, hy⟩) ?_
    by_cases hxb : x ∈ ball (latticePt n y) ((3 : ℝ) ^ n / 2)
    · exact Or.inl hxb
    · refine Or.inr ?_
      rw [frontier, isOpen_ball.interior_eq, closure_ball _ h3.ne']
      exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact hy, hxb⟩
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le s _).trans (Finset.sum_le_sum fun y hy ↦ ?_))
  rw [Dimension.cube_eq_ball]
  refine (measure_union_le _ _).trans ?_
  rw [hfr y hy, add_zero]

/-- For `r + 5·3^n ≤ R`, the cube `Q + □_{n+2}` of a cell `Q` meeting `ball 0 r` lies in `ball 0 R`. -/
theorem quenched_cell_window {r R : ℝ} {n : ℤ} (hrR : r + 5 * (3 : ℝ) ^ n ≤ R) {y : Fin d → ℤ}
    (h : ∃ x ∈ ball (0 : Vec d) r, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2) :
    cube (latticePt n y) (n + 2) ⊆ ball 0 R := by
  obtain ⟨x, hx, hxy⟩ := h
  intro z hz
  rw [mem_cube_iff_norm_sub_lt] at hz
  rw [mem_ball_zero_iff] at hx ⊢
  have h9 : (3 : ℝ) ^ (n + 2) = 9 * 3 ^ n := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have : ‖z‖ ≤ ‖x‖ + ‖x - latticePt n y‖ + ‖z - latticePt n y‖ := by
    calc ‖z‖ = ‖x + (latticePt n y - x) + (z - latticePt n y)‖ := by congr 1; abel
      _ ≤ ‖x + (latticePt n y - x)‖ + ‖z - latticePt n y‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖latticePt n y - x‖ + ‖z - latticePt n y‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_sub_rev (latticePt n y) x]
  rw [h9] at hz
  linarith

end

section
/-! ### Quenched exponents, Step 4: `E ↦ ξ·𝓜(E)ξ` of a positive semidefinite vector measure is a finite measure (08:303) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal

theorem quenched_psd_measure {d : ℕ} (μ : VectorMeasure (Vec d) (Mat d))
    (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef) (ξ : Vec d) :
    ∃ m : Measure (Vec d), IsFiniteMeasure m ∧ ∀ E, MeasurableSet E →
      m E = ENNReal.ofReal (vecDot ξ (matVecMul (μ E) ξ)) := by
  classical
  let f : Mat d →+ ℝ :=
    { toFun := fun B ↦ vecDot ξ (matVecMul B ξ)
      map_zero' := by simp [vecDot, matVecMul]
      map_add' := fun A B ↦ by
        simp only [vecDot, matVecMul, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add] }
  have hf : Continuous f := by
    show Continuous fun B : Mat d ↦ vecDot ξ (matVecMul B ξ)
    simp only [vecDot, matVecMul]; fun_prop
  set s : SignedMeasure (Vec d) := μ.mapRange f hf with hs
  have hs0 : ∀ E, MeasurableSet E → 0 ≤ s E := fun E hE ↦ by
    rw [hs, VectorMeasure.mapRange_apply]; exact extwo_quad_nonneg (hpsd E hE) ξ
  have h0 : 0 ≤[Set.univ] s := (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2
    fun j hj _ ↦ by simpa using hs0 j hj
  refine ⟨s.toMeasureOfZeroLE Set.univ MeasurableSet.univ h0, inferInstance, fun E hE ↦ ?_⟩
  have := SignedMeasure.toMeasureOfZeroLE_real_apply s h0 MeasurableSet.univ hE
  have e : s (Set.univ ∩ E) = vecDot ξ (matVecMul (μ E) ξ) := by
    rw [Set.univ_inter, hs, VectorMeasure.mapRange_apply]; rfl
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal (this.trans e)

end

section
/-! ### Quenched exponents, Step 4: `exoscCells` over `□_k` is `|□_k|` times the cell average (08:303-304) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

theorem quenched_exoscCells_set {d : ℕ} [NeZero d] {k : ℤ} (hk : k ≤ 0) {n : ℤ} (hn : -k ≤ n) (ω : ℤ → ShellField d)
    (ξ : Vec d) :
    exoscCells (cube (0 : Vec d) k) ω ξ 2 n = ∑ᶠ y ∈ cellIndex d (-n) k, (3 : ℝ) ^ (-(n * (d : ℤ))) *
      vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-n) y) (-n) ω) ξ) ^ (2 : ℝ) := by
  have hset : {y ∈ cellIndex d (-n) 0 | (cube (latticePt (-n) y) (-n) ∩ cube (0 : Vec d) k).Nonempty} =
      cellIndex d (-n) k := by
    ext y
    refine ⟨fun hy ↦ quenched_cell_meets (by omega) hy.2, fun hy ↦ ⟨quenched_cellIndex_mono hk hy, ?_⟩⟩
    refine ⟨latticePt (-n) y, ?_, ?_⟩
    · rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity
    · rw [← ivcells_mem_cellIndex]; exact hy
  unfold exoscCells
  rw [hset]

theorem quenched_exoscCells_eq {d : ℕ} [NeZero d] {k : ℤ} (hk : k ≤ 0) {n : ℤ} (hn : -k ≤ n) (ω : ℤ → ShellField d)
    (ξ : Vec d) :
    exoscCells (cube (0 : Vec d) k) ω ξ 2 n = (3 : ℝ) ^ (k * (d : ℤ)) *
      cellAvg (cellIndex d (-n) k) (fun y ↦
        vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-n) y) (-n) ω) ξ)) := by
  have hfin : (cellIndex d (-n) k).Finite := finite_cellIndex d _ _
  rw [quenched_exoscCells_set hk hn, finsum_mem_eq_finite_toFinset_sum _ hfin, quenched_cellAvg_eq hfin
    (fun z ↦ vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-n) z) (-n) ω) ξ))]
  have hc : ((cellIndex d (-n) k).ncard : ℝ) = (3 : ℝ) ^ (d * (k + n)) := by
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega)]
    have : (k - -n).toNat = (k + n).toNat := by omega
    rw [this]; push_cast
    have : ((d * (k + n).toNat : ℕ) : ℤ) = d * (k + n) := by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]
    rw [← zpow_natCast, this]
  have hne : ((cellIndex d (-n) k).ncard : ℝ) ≠ 0 := by rw [hc]; positivity
  simp only [Real.rpow_two, vecNorm_sq_eq_vecNormSq, ← Finset.mul_sum]
  rw [hc]
  have e : (3 : ℝ) ^ (-(n * (d : ℤ))) = (3 : ℝ) ^ (k * (d : ℤ)) / (3 : ℝ) ^ (d * (k + n)) := by
    rw [eq_div_iff (by positivity), ← zpow_add₀ (by norm_num)]; congr 1; ring
  rw [e]; ring

end

end IntermittentField
