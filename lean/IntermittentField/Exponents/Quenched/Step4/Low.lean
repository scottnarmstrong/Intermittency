module

public import IntermittentField.Exponents.Oscillation.Sum.Sum
public import IntermittentField.Exponents.Quenched.Cells
public import IntermittentField.Inviscid.Cells.Structure
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Exponents.Second.Pass2.Integrate

/-!
# Step 4: the lower bound by the scale sum (08:303-308).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 4: the cells covering `B_r` and the second line of (e.ex.as) (08:303-305) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Metric
open scoped ENNReal Classical

variable {d : ℕ}

/-- The finite set of cells of scale `n` meeting the ball `B_r` and lying in `□_k`. -/
noncomputable def quenchedZ (d : ℕ) (n k : ℤ) (r : ℝ) : Finset (Fin d → ℤ) :=
  (finite_cellIndex d n k).toFinset.filter fun y ↦ ∃ x ∈ ball (0 : Vec d) r, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2

theorem quenched_window_mem {k : ℤ} {r : ℝ} {n : ℤ} (hrR : r + 5 * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ k / 2)
    {y : Fin d → ℤ} (h : ∃ x ∈ ball (0 : Vec d) r, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2) :
    cube (latticePt n y) (n + 2) ⊆ cube (0 : Vec d) k ∧ y ∈ cellIndex d n k := by
  have hw := quenched_cell_window hrR h
  rw [← Dimension.cube_eq_ball 0 k] at hw
  refine ⟨hw, ivcells_mem_cellIndex.2 (hw ?_)⟩
  rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
  positivity

theorem quenched_mem_Z {k : ℤ} {r : ℝ} {n : ℤ} (hrR : r + 5 * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ k / 2)
    {y : Fin d → ℤ} :
    y ∈ quenchedZ d n k r ↔ ∃ x ∈ ball (0 : Vec d) r, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2 := by
  unfold quenchedZ
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(quenched_window_mem hrR h).2, h⟩⟩

/-- `ξ·μ(B_r)ξ ≤ ∑_{Q ∈ Z} ξ·μ(Q)ξ` and the second line of (e.ex.as) on each cell, for a function `u`. -/
theorem quenched_sum_bound {k : ℤ} (hk0 : k ≤ 0) {μω : VectorMeasure (Vec d) (Mat d)}
    (hpsd : ∀ E, MeasurableSet E → (μω E).PosSemidef)
    (hfr : ∀ (n : ℤ) (y : Fin d → ℤ), ball (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube 0 0) →
      μω (frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) = 0)
    (ξ : Vec d) (u : Vec d → ℝ) {γ CY r : ℝ} {j : ℕ}
    (hrR : r + 5 * (3 : ℝ) ^ (-(j : ℤ)) ≤ (3 : ℝ) ^ k / 2)
    (hY : ∀ y ∈ cellIndex d (-(j : ℤ)) 0, cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2) ⊆ cube 0 0 →
      vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
          μω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) ≤
        CY * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) *
          cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2) u ^ 2) :
    vecDot ξ (matVecMul (μω (ball 0 r)) ξ) ≤ CY * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) *
      ∑ y ∈ quenchedZ d (-(j : ℤ)) k r, (3 : ℝ) ^ (-((j : ℤ) * d)) *
        cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2) u ^ (2 : ℝ) := by
  obtain ⟨m, hmfin, hm⟩ := quenched_psd_measure μω hpsd ξ
  set n : ℤ := -(j : ℤ) with hn
  set Z := quenchedZ d n k r with hZ
  have hbm : ∀ (c : Vec d) (l : ℤ), MeasurableSet (cube c l) := fun c l ↦ by
    rw [Dimension.cube_eq_ball]; exact measurableSet_ball
  have hs : ∀ y, (∃ x ∈ ball (0 : Vec d) r, ‖x - latticePt n y‖ ≤ (3 : ℝ) ^ n / 2) → y ∈ Z :=
    fun y h ↦ (quenched_mem_Z hrR).2 h
  have hfrm : ∀ y ∈ Z, m (frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) = 0 := by
    intro y hy
    obtain ⟨hw, -⟩ := quenched_window_mem hrR ((quenched_mem_Z hrR).1 hy)
    have hsub : ball (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube 0 0) := by
      rw [← Dimension.cube_eq_ball]
      exact ((TwoLevel.chainA_cube_subset _ (by omega : n ≤ n + 2)).trans
        (hw.trans (TwoLevel.chainA_cube_subset 0 hk0))).trans subset_closure
    rw [hm _ isClosed_frontier.measurableSet, hfr n y hsub]
    simp [vecDot, matVecMul]
  have hcov := quenched_cover (m := m) (r := r) n Z hs hfrm
  have hq0 : ∀ y, 0 ≤ vecDot ξ (matVecMul (μω (cube (latticePt n y) n)) ξ) := fun y ↦
    extwo_quad_nonneg (hpsd _ (hbm _ _)) ξ
  rw [hm _ measurableSet_ball, Finset.sum_congr rfl fun y _ ↦ hm _ (hbm _ _),
    ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hq0 y,
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun y _ ↦ hq0 y)] at hcov
  refine hcov.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  obtain ⟨hw, hyk⟩ := quenched_window_mem hrR ((quenched_mem_Z hrR).1 hy)
  have hy0 : y ∈ cellIndex d n 0 :=
    ivcells_mem_cellIndex.2 (TwoLevel.chainA_cube_subset 0 hk0 (ivcells_mem_cellIndex.1 hyk))
  have h1 := hY y hy0 (hw.trans (TwoLevel.chainA_cube_subset 0 hk0))
  rw [quenched_vecDot_smul] at h1
  have hV : (volume (cube (latticePt n y) n)).toReal = (3 : ℝ) ^ (-((j : ℤ) * d)) := by
    rw [AnomalousScaling.TwoLevel.chain_volume_cube, ← zpow_natCast, ← zpow_mul, hn, neg_mul]
  rw [hV] at h1
  have hVp : (0 : ℝ) < (3 : ℝ) ^ (-((j : ℤ) * d)) := by positivity
  rw [Real.rpow_two]
  calc vecDot ξ (matVecMul (μω (cube (latticePt n y) n)) ξ)
      = (3 : ℝ) ^ (-((j : ℤ) * d)) * (((3 : ℝ) ^ (-((j : ℤ) * d)))⁻¹ *
          vecDot ξ (matVecMul (μω (cube (latticePt n y) n)) ξ)) := by field_simp
    _ ≤ (3 : ℝ) ^ (-((j : ℤ) * d)) * (CY * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) *
          cubeOscillation (cube (latticePt n y) (n + 2)) (n + 2) u ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hVp.le
    _ = _ := by ring

end

section
/-! ### Quenched exponents, Step 4: the lower bound by the scale sum (08:303-308) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_hlow {d : ℕ} [NeZero d] {k : ℤ} (hk0 : k ≤ 0) {ω : ℤ → ShellField d}
    {μω : VectorMeasure (Vec d) (Mat d)} (hpsd : ∀ E, MeasurableSet E → (μω E).PosSemidef)
    (hfr : ∀ (n : ℤ) (y : Fin d → ℤ), ball (latticePt n y) ((3 : ℝ) ^ n / 2) ⊆ closure (cube 0 0) →
      μω (frontier (ball (latticePt n y) ((3 : ℝ) ^ n / 2))) = 0)
    {ξ : Vec d} (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x)
    {γ CY : ℝ} (hCY : 0 < CY)
    (hY : ∀ᶠ j : ℕ in atTop, ∀ y ∈ cellIndex d (-(j : ℤ)) 0,
      cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2) ⊆ cube 0 0 →
        vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) ≤
          CY * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) *
            cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2) (inviscidSolution 0 ξ ω) ^ 2)
    (hpos : 0 < vecDot ξ (matVecMul (μω (cube 0 k)) ξ)) :
    ∃ (c K : ℝ) (j₁ : ℕ), 0 < c ∧ 0 < K ∧ ∀ j : ℕ, j₁ ≤ j →
      ENNReal.ofReal (c * (3 : ℝ) ^ (γ * (j : ℝ)) / ((j : ℝ) + 3) ^ 24) ≤ ENNReal.ofReal K *
        ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ (-((2 + 1) / 2 : ℝ))) ^ n *
          exoscCells (cube (0 : Vec d) k) ω ξ 2 (((j + (n - 2) : ℕ) : ℤ))) := by
  obtain ⟨C₁, hC₁, HO⟩ := exosc_osc_pow_le d
  obtain ⟨m, hmfin, hm⟩ := quenched_psd_measure μω hpsd ξ
  set R : ℝ := (3 : ℝ) ^ k / 2 with hR
  have hR0 : 0 < R := by positivity
  have hUb : cube (0 : Vec d) k = ball 0 R := Dimension.cube_eq_ball 0 k
  have hmU : 0 < m (ball 0 R) := by
    rw [← hUb, hm _ (by rw [hUb]; exact measurableSet_ball)]; exact ENNReal.ofReal_pos.2 hpos
  obtain ⟨r, hrR, hr⟩ := quenched_exists_ball hR0 hmU
  have ha : 0 < vecDot ξ (matVecMul (μω (ball 0 r)) ξ) := by
    rw [hm _ measurableSet_ball] at hr; exact ENNReal.ofReal_pos.1 hr
  have ht : Tendsto (fun j : ℕ ↦ 5 * ((1 : ℝ) / 3) ^ j) atTop (𝓝 (5 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 5
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by linarith : 5 * (0 : ℝ) < R - r)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hY
  have hK0 : 0 < (C₁ ^ (2 : ℝ) * ((1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ ((2 : ℝ) - 1)) := by
    have h1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos (inv_pos.2 (by linarith)) _)
  refine ⟨vecDot ξ (matVecMul (μω (ball 0 r)) ξ) / CY, _, max N N2, div_pos ha hCY, hK0, fun j hj ↦ ?_⟩
  have hjN := hN j (le_of_max_le_left hj)
  have hrR' : r + 5 * (3 : ℝ) ^ (-(j : ℤ)) ≤ (3 : ℝ) ^ k / 2 := by
    have e : (3 : ℝ) ^ (-(j : ℤ)) = (1 / 3) ^ j := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [e]; linarith
  have hS := quenched_sum_bound hk0 hpsd hfr ξ (inviscidSolution 0 ξ ω) hrR'
    (hN2 j (le_of_max_le_right hj))
  have e2 : ((2 : ℕ) : ℤ) - (j : ℤ) = -(j : ℤ) + 2 := by push_cast; ring
  have hpt := exosc_sum_pointwise (p := 2) (by norm_num) (K := ENNReal.ofReal (C₁ ^ (2 : ℝ) *
      ((1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ ((2 : ℝ) - 1))) 2 (j : ℤ) (cube 0 k)
    (TwoLevel.chainA_cube_subset 0 hk0) (quenchedZ d (-(j : ℤ)) k r) (fun _ ↦ (3 : ℝ) ^ (-((j : ℤ) * d)))
    (C₀ := 1) zero_le_one (fun _ _ ↦ by positivity) (fun _ _ ↦ (one_mul _).ge)
    (fun y hy ↦ by rw [e2]; exact (quenched_window_mem hrR' ((quenched_mem_Z hrR').1 hy)).1) ξ ω hlin
    (fun z ↦ HO 2 le_rfl _ z _ (continuous_inviscidSolution 0 ξ ω) 2)
  beta_reduce at hpt
  rw [e2] at hpt
  simp only [one_mul, Nat.cast_add] at hpt ⊢
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpt
  set S := ∑ y ∈ quenchedZ d (-(j : ℤ)) k r, (3 : ℝ) ^ (-((j : ℤ) * d)) *
    cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2) (inviscidSolution 0 ξ ω) ^ (2 : ℝ)
  have hT : (0 : ℝ) < ((j : ℝ) + 3) ^ 24 := by positivity
  have hE : (3 : ℝ) ^ (-(γ * j)) * (3 : ℝ) ^ (γ * (j : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hE0 : (0 : ℝ) < (3 : ℝ) ^ (γ * (j : ℝ)) := by positivity
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  calc vecDot ξ (matVecMul (μω (ball 0 r)) ξ) * (3 : ℝ) ^ (γ * (j : ℝ))
      ≤ (CY * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) * S) * (3 : ℝ) ^ (γ * (j : ℝ)) :=
        mul_le_mul_of_nonneg_right hS hE0.le
    _ = S * (CY * ((j : ℝ) + 3) ^ 24) := by linear_combination (CY * ((j : ℝ) + 3) ^ 24 * S) * hE

end

end IntermittentField
