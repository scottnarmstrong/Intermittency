module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Oscillation.Sum.Sum
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Oscillation.Recursion.Iterate
import ScalarMultifractal.Oscillation.Recursion.Moment
import ScalarMultifractal.Oscillation.Recursion.Neighbour
import ScalarMultifractal.Pressure.Energy.Average

/-!
# The oscillations on the enlarged cells

`𝔼 ⨍_Q M(9Q; u_ξ)^p ≤ C (N+3)^B 𝒮⁰_p(N)`, the average over the cells `Q` of scale `-N` of `A_*`, for all `N ≥ 2`,
uniformly in the law, the unit vectors and `p ∈ [1, P]` (Step 3 of the proof of Theorem 3.6(a),
`sections/06-pressure.tex:140`). The cube `9Q` has the scale `-(N-2)`, so its oscillation is bounded by those of the
cells of this scale which meet it. For `N ≥ 3` the cubes `9Q` lie in a compact subset of `D`, and Proposition 6.5(a)
applies; for `N = 2` the only one is `D`, and the maximum principle gives the bound.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField ScalarMultifractal.Cells
  ScalarMultifractal.Oscillation.Recursion
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Pressure.EnergyLimit

variable {d : ℕ}

/-- The enlarged cells `9Q`, `Q` a cell of `A_*` of scale `-N ≤ -3`, lie in the closed ball of radius `1/4`. -/
private theorem enlarged_cell_subset_closedBall {N : ℕ} (hN : 3 ≤ N) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d (-(N : ℤ)) (-2)) :
    cube (latticePt (-(N : ℤ)) y) (-((N - 2 : ℕ) : ℤ)) ⊆ Metric.closedBall 0 (1 / 4) := by
  intro x hx
  have h : cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∈ cubeCells (0 : Fin d → ℤ) (-2) (-(N : ℤ)) (by omega) :=
    mem_cubeCells.2 ⟨y, hy, by rw [TwoLevel.latticePt_zero, zero_add]⟩
  have h1 := subset_of_mem_cubeCells h (latticePt_mem_cube (-(N : ℤ)) y)
  rw [TwoLevel.latticePt_zero] at h1
  rw [mem_cube_iff_norm_sub_lt] at hx h1
  rw [mem_closedBall_zero_iff]
  have h2 : (3 : ℝ) ^ (-((N - 2 : ℕ) : ℤ)) ≤ 3 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 := norm_add_le (x - latticePt (-(N : ℤ)) y) (latticePt (-(N : ℤ)) y)
  rw [sub_add_cancel] at h3
  rw [sub_zero] at h1
  have h4 := hx.trans_le (div_le_div_of_nonneg_right h2 zero_le_two)
  norm_num at h1 h4
  linarith only [h1, h3, h4]

/-- The weights of the average over the cells: `1 / #𝒞_{-N}(A_*) = 9^d |Q|`. -/
private theorem inv_card_cubeCells (N : ℕ) (hN : -(N : ℤ) ≤ -2) (c : Vec d) :
    ((cubeCells (d := d) 0 (-2) (-(N : ℤ)) hN).card : ℝ≥0∞)⁻¹ = 9 ^ d * volume (cube c (-(N : ℤ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have e : ((-2 : ℤ) - -((k + 2 : ℕ) : ℤ)).toNat = k := by omega
  have h9 : (9 : ℝ≥0∞) ^ d = ENNReal.ofReal (9 ^ d) := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [card_cubeCells, e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity), volume_cube_eq_ofReal,
    h9, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (3 : ℝ) ^ ((d : ℝ) * ((-((k + 2 : ℕ) : ℤ) : ℤ) : ℝ)) = ((3 : ℝ) ^ (d * (k + 2)))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h1, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, mul_add, pow_add, mul_comm 2 d]
  push_cast
  field_simp

/-- **The oscillations on the enlarged cells** (Step 3 of Theorem 3.6(a)): the mean of `⨍_Q M(9Q; u_ξ)^p` over the cells of
scale `-N` of `A_*` is at most `C (N+3)^B 𝒮⁰_p(N)`, for every `N ≥ 2`. -/
theorem exists_enlarged_oscillation_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ e' : Vec d, vecNorm ξ = 1 → vecNorm e' = 1 → ∀ p ∈ Set.Icc 1 P, ∀ (N : ℤ) (hN : 2 ≤ N),
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2) (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ B) * inviscidStructureFn M e' p N hN := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_oscMoment_le d hd cstar hcstar P hP
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_aemeasurable_ediam d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, H₃⟩ := exists_oscMoment_crude d hd cstar hcstar.1
  obtain ⟨γ₄, hγ₄, H₄⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hle
  have hKD : Metric.closedBall (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun x hx ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    linarith only [mem_closedBall_zero_iff.1 hx]
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ h₁ _ (isCompact_closedBall _ _) hKD
  set D : ℝ := (max 1 √d * (4 / 3)) ^ P with hD
  have hD1 : 1 ≤ max 1 √d * (4 / 3) := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by norm_num)
  have hD0 : 0 < D := by positivity
  refine ⟨9 ^ d * (6 ^ d) ^ P * (C + D), C, by positivity, hC.le, fun M hM hrot ξ e' hξ he' p hp N hN ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  lift N to ℕ using by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 3 := by linarith only [N.cast_nonneg (α := ℝ)]
  have hs : -(N : ℤ) + 2 = -((N - 2 : ℕ) : ℤ) := by omega
  -- the compact set and the bound for the cells of scale `-(N-2)` near it
  obtain ⟨K, hK, hV⟩ : ∃ K : Set (Vec d), (∀ y ∈ cellIndex d (-(N : ℤ)) (-2),
      cube (latticePt (-(N : ℤ)) y) (-((N - 2 : ℕ) : ℤ)) ⊆ cube 0 0 ∧
        cube (latticePt (-(N : ℤ)) y) (-((N - 2 : ℕ) : ℤ)) ⊆ K) ∧
      oscMoment M ξ p (N - 2) K ≤
        ENNReal.ofReal ((C + D) * ((N : ℝ) + 3) ^ C) * inviscidStructureFn M e' p N hN := by
    rcases eq_or_lt_of_le (show 2 ≤ N by omega) with rfl | hN3
    · refine ⟨Set.univ, fun y hy ↦ ⟨?_, Set.subset_univ _⟩, ?_⟩
      · have hy : y ∈ cellIndex d (-2) (-2) := hy
        rw [Fresh.cellIndex_self_eq_singleton, Set.mem_singleton_iff] at hy
        rw [hy, TwoLevel.latticePt_zero]
        exact le_rfl
      · have h := ENNReal.rpow_le_rpow (H₃ γ hγ h₃ M hM hrot ξ hξ p hp.1 0 Set.univ) hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, pow_zero, mul_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h
        refine h.trans (le_trans ?_ (mul_le_mul' le_rfl ((H₄ γ hγ h₄ M hM hrot p hp.1 e' he').2 _ hN)))
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc √d ^ p ≤ (max 1 √d * (4 / 3) * (3 / 4)) ^ p := by
              refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
              linarith only [le_max_right 1 √(d : ℝ)]
          _ = (max 1 √d * (4 / 3)) ^ p * (3 / 4) ^ p := Real.mul_rpow (by positivity) (by norm_num)
          _ ≤ D * (3 / 4) ^ p := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hD1 hp.2) (by positivity)
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (by linarith only [hC] : D ≤ C + D).trans
                (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hN1 hC.le))
    · refine ⟨_, fun y hy ↦ ⟨(enlarged_cell_subset_closedBall hN3 hy).trans hKD,
        enlarged_cell_subset_closedBall hN3 hy⟩, ?_⟩
      refine (H₁ M hM hrot ξ hξ p hp e' he' (N - 2) N (Nat.sub_le _ _) hN).trans ?_
      gcongr
      linarith only [hD0]
  have hn : -(N : ℤ) ≤ -2 := by omega
  have hsum := sum_oscillation_le_oscMoment M ξ hp.1 (H₂ γ hγ h₂ M hM hrot ξ)
    (m := N) (m' := N - 2) (l := -(N : ℤ)) (by omega) (by omega) (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset id
    (fun y _ i ↦ by
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, id_eq, sub_self, abs_zero]
      positivity)
    (fun y hy ↦ hK y ((Set.Finite.mem_toFinset _).1 hy))
    (fun _ ↦ ((cubeCells (d := d) 0 (-2) (-(N : ℤ)) hn).card : ℝ≥0∞)⁻¹) (A := 9 ^ d)
    fun y _ ↦ (inv_card_cubeCells N hn _).le
  have h6 : (9 : ℝ≥0∞) ^ d * (6 ^ d) ^ p ≤ ENNReal.ofReal (9 ^ d * (6 ^ d) ^ P) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hp.2)
  calc _ = ∫⁻ ω, ∑ y ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset,
        ((cubeCells (d := d) 0 (-2) (-(N : ℤ)) hn).card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (cubeOscillation
          (cube (latticePt (-(N : ℤ)) (id y)) (-((N - 2 : ℕ) : ℤ))) (-((N - 2 : ℕ) : ℤ))
          (inviscidSolution 0 ξ ω)) ^ p ∂M.P.toMeasure := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Energy.ofReal_cellAvg_cellIndex hn (g := fun y ↦ cubeOscillation (cube (latticePt (-(N : ℤ)) y)
          (-(N : ℤ) + 2)) (-(N : ℤ) + 2) (inviscidSolution 0 ξ ω) ^ p)
          fun y ↦ Real.rpow_nonneg (exosc_cubeOscillation_nonneg _ _ _) _, div_eq_mul_inv, mul_comm, Finset.mul_sum, hs]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [ENNReal.ofReal_rpow_of_nonneg (exosc_cubeOscillation_nonneg _ _ _) hp0.le, id_eq]
    _ ≤ _ := hsum.trans (mul_le_mul' h6 hV)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Int.cast_natCast, ← mul_assoc]

end ScalarMultifractal.Pressure.EnergyLimit
