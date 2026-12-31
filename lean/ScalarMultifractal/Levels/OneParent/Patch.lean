module

public import ScalarMultifractal.Levels.OneParent.Energy
public import ScalarMultifractal.Levels.OneParent.Regions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cells.Bound
import Mathlib.Analysis.Convex.Measure
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Levels.OneParent.Chain
import ScalarMultifractal.Levels.Surfaces.MaxPrinciple

/-!
# A patch with energy

Source: `sections/07-levels.tex:120` (proof of Proposition 7.5, Step 5: "a patch with energy"). If the energy
densities of the cells near one surface are at most `η`, the solution is nearly constant near the surface, by the
oscillation bounds of the cells and chains of neighbouring cells. By the maximum principle it is nearly constant
inside, and the energy density of the cell `I` is at most a constant times `η`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.LOne ScalarMultifractal.Levels.Surfaces

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

private theorem volume_cube_real_pos (q : Vec d) (k : ℤ) : 0 < (volume (cube q k)).toReal := by
  rw [chain_volume_cube]
  positivity

/-- The means over a cube and a subcube of the next scale. -/
private theorem abs_average_sub_le {q p : Vec d} {k : ℤ} (h : cube q k ⊆ cube p (k + 1)) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube p (k + 1)))) :
    |volumeAverage (cube q k) f - volumeAverage (cube p (k + 1)) f| ≤
      3 ^ d * ((3 : ℝ) ^ (k + 1) * cubeOscillation (cube p (k + 1)) (k + 1) f) := by
  have : IsFiniteMeasure (volume.restrict (cube p (k + 1))) := isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  have : IsFiniteMeasure (volume.restrict (cube q k)) := isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  set a := volumeAverage (cube p (k + 1)) f with ha
  have hg : MemLp (fun x ↦ f x - a) 2 (volume.restrict (cube p (k + 1))) := hf.sub (memLp_const a)
  have hg' : MemLp (fun x ↦ f x - a) 2 (volume.restrict (cube q k)) := hg.mono_measure (Measure.restrict_mono h le_rfl)
  have h1 : volumeAverage (cube q k) (fun x ↦ f x - a) = volumeAverage (cube q k) f - a := by
    rw [volumeAverage, volumeAverage, integral_sub ((hf.mono_measure (Measure.restrict_mono h le_rfl)).integrable one_le_two)
      (integrable_const _), setIntegral_const, measureReal_def, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ (volume_cube_real_pos q k).ne']
  have h2 := Algsuperdiff.Section4.Provider.ExcessDecay.abs_volumeAverage_le_normalizedL2On (measurableSet_cube q k)
    (volume_cube_real_pos q k) (hg'.integrable one_le_two) hg'.integrable_sq
  rw [h1] at h2
  have h3 := Algsuperdiff.Section4.Support.normalizedL2On_le_of_subset h (volume_cube_real_pos _ _) (volume_cube_real_pos q k) hg.integrable_sq
  have h4 : (3 : ℝ) ^ (k + 1) * cubeOscillation (cube p (k + 1)) (k + 1) f = normalizedL2On (cube p (k + 1)) fun x ↦ f x - a := by
    rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  rw [h4]
  refine h2.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ (normalizedL2On_nonneg _ _)))
  rw [chain_volume_cube, chain_volume_cube, zpow_add_one₀ three_ne_zero, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  exact Real.sqrt_le_left (by positivity) |>.2 (by nlinarith [one_le_pow₀ (n := d) (by norm_num : (1 : ℝ) ≤ 3)])

/-- A function close to a constant has a small oscillation. -/
private theorem cubeOscillation_le_of_ae {q : Vec d} {k : ℤ} {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube q k))) {A b : ℝ}
    (hA : 0 ≤ A) (h : ∀ᵐ x ∂volume.restrict (cube q k), |f x - b| ≤ A) : cubeOscillation (cube q k) k f ≤ (3 : ℝ) ^ (-k) * A := by
  have : IsFiniteMeasure (volume.restrict (cube q k)) := isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_sub_volumeAverage_le (measurableSet_cube q k) (volume_cube_real_pos q k)
    (volume_cube_lt_top _ _).ne (hf.integrable one_le_two) hf.integrable_sq b).trans ?_
  exact Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_le_of_ae_abs_le (volume_cube_pos q k) (volume_cube_lt_top _ _).ne hA
    (hf.sub (memLp_const b)) h

/-- The cubes centred near a surface lie in `81 I`. -/
theorem cube_subset_of_mem_nearCells (hd : 1 ≤ d) {c : Vec d} {m j : ℕ} (hj : j ≤ m) {z : Fin d → ℤ} (hz : z ∈ nearCells c m j) {k : ℤ}
    (hk : k ≤ boxScale d m + 6) : cube (latticePt (boxScale d m) z) k ⊆ cube c (4 - (m : ℤ)) := by
  rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
  refine Metric.ball_subset_ball' ?_
  have h := (abs_le.1 (mem_nearCells_iff.1 hz)).2
  have h1 := zpow_boxScale_le_cell hd m
  have h2 := surfaceRadius_le hj
  have h3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (boxScale d m + 6) := zpow_le_zpow_right₀ (by norm_num) hk
  rw [zpow_add₀ three_ne_zero] at h3
  have h4 : (3 : ℝ) ^ (6 : ℤ) = 729 := by norm_num
  have h5 : (3 : ℝ) ^ (4 : ℤ) = 81 := by norm_num
  rw [dist_eq_norm, show (4 : ℤ) - m = -(m : ℤ) + 4 by ring, zpow_add₀ three_ne_zero, h5]
  rw [h4] at h3
  linarith [zpow_pos (three_pos : (0 : ℝ) < 3) (-(m : ℤ))]

/-- The mean energy as an average. -/
theorem meanEnergy_eq_volumeAverage [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (ξ q : Vec d) (i : ℤ) :
    meanEnergy M ω ξ q i = volumeAverage (cube q i) (energyDensity M ω ξ) := by
  rw [meanEnergy, volumeAverage, chain_volume_cube, div_eq_inv_mul]

/-- The mean energy of a cube of scale `v + 1` is bounded by those of its cells. -/
private theorem meanEnergy_succ_le [NeZero d] {M : ABKModel d} {ω : ℤ → ShellField d} {ξ : Vec d} {v : ℤ} {z : Fin d → ℤ} {η : ℝ} (hη : 0 ≤ η)
    (hz : cube (latticePt v z) (v + 1) ⊆ cube 0 0)
    (h : ∀ z' : Fin d → ℤ, ‖latticePt v z' - latticePt v z‖ ≤ 3 / 2 * (3 : ℝ) ^ v → meanEnergy M ω ξ (latticePt v z') v ≤ η) :
    meanEnergy M ω ξ (latticePt v z) (v + 1) ≤ η := by
  rw [meanEnergy_eq_volumeAverage, volumeAverage_eq_cellAvg (n := v) (by omega) _ ((integrableOn_energyDensity M ω ξ).mono_set hz)]
  refine ivcells_cellAvg_le hη fun y ↦ ?_
  have h1 := mem_cube_iff_norm_sub_lt.1 (IntermittentField.mem_cellIndex_iff_cube.1 y.2)
  rw [sub_zero, zpow_add_one₀ three_ne_zero] at h1
  rw [← latticePt_add, ← meanEnergy_eq_volumeAverage]
  refine h _ ?_
  rw [latticePt_add, add_sub_cancel_left]
  linarith

/-- The distance of the centre of a neighbour from the surface. -/
theorem abs_norm_sub_radius_le {c : Vec d} {m j : ℕ} {z z' : Fin d → ℤ} {r r' : ℝ}
    (hz : |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ r * (3 : ℝ) ^ boxScale d m)
    (h : ‖latticePt (boxScale d m) z' - latticePt (boxScale d m) z‖ ≤ r' * (3 : ℝ) ^ boxScale d m) {s : ℝ} (hr : r + r' ≤ s) :
    |‖latticePt (boxScale d m) z' - c‖ - surfaceRadius m j| ≤ s * (3 : ℝ) ^ boxScale d m := by
  have h1 := abs_le.1 hz
  have h3 := abs_le.1 ((abs_norm_sub_norm_le (latticePt (boxScale d m) z' - c) (latticePt (boxScale d m) z - c)).trans_eq
    (by rw [sub_sub_sub_cancel_right]))
  have h4 := mul_le_mul_of_nonneg_right hr (zpow_pos (three_pos : (0 : ℝ) < 3) (boxScale d m)).le
  exact abs_le.2 ⟨by linarith [h1.1, h1.2, h3.1, h3.2], by linarith [h1.1, h1.2, h3.1, h3.2]⟩

/-- **The solution is nearly constant near the surface**: if the normalized oscillations in the cubes of scale `v + 1` near the surface
are at most `μ`, and every cell obeys the bound `B` of the supremum by the mean square. -/
private theorem exists_const_near (hd : 2 ≤ d) {c : Vec d} {m j : ℕ} (hj : j ≤ m) (hc : cube c (4 - (m : ℤ)) ⊆ cube 0 0)
    (u : H1Function (cube (0 : Vec d) 0)) {B μ : ℝ} (hB0 : 0 ≤ B) (hμ : 0 ≤ μ)
    (hosc : ∀ z : Fin d → ℤ, |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 1 * (3 : ℝ) ^ boxScale d m →
      cubeOscillation (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (boxScale d m + 1) u.toFun ≤ μ)
    (hB : ∀ z ∈ nearCells c m j, ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
      |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
        B * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
          volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) :
    ∃ b : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), surfaceRadius m j - (3 : ℝ) ^ boxScale d m / 2 < ‖x - c‖ → ‖x - c‖ < surfaceRadius m j →
      |u.toFun x - b| ≤ (3 * B + 192 * d * 3 ^ d) * (3 : ℝ) ^ (-(m : ℤ)) * μ := by
  set v := boxScale d m with hv
  set ρ := surfaceRadius m j with hρ
  have h3 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  have hS (z : Fin d → ℤ) (hz : |‖latticePt v z - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v) : z ∈ nearCells c m j :=
    abs_norm_sub_radius_le hz (r' := 0) (by simp) (by norm_num)
  have hsub (z) (hz : z ∈ nearCells c m j) : cube (latticePt v z) (v + 1) ⊆ cube 0 0 :=
    (cube_subset_of_mem_nearCells (by omega) hj hz (by omega)).trans hc
  let g : (Fin d → ℤ) → ℝ := fun z ↦ volumeAverage (cube (latticePt v z) (v + 1)) u.toFun
  have hmem (z) (hz : z ∈ nearCells c m j) : MemLp u.toFun 2 (volume.restrict (cube (latticePt v z) (v + 1))) :=
    u.memL2.mono_measure (Measure.restrict_mono (hsub z hz) le_rfl)
  -- the grid in units of `3^v`
  let c' : Fin d → ℝ := ((3 : ℝ) ^ v)⁻¹ • c
  let R := ρ / (3 : ℝ) ^ v
  have hR : 0 ≤ R := div_nonneg (surfaceRadius_pos m j).le h3.le
  have hnear (z : Fin d → ℤ) : |‖(fun k ↦ (z k : ℝ)) - c'‖ - R| ≤ 1 ↔ |‖latticePt v z - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v := by
    have e : latticePt v z - c = (3 : ℝ) ^ v • ((fun k ↦ (z k : ℝ)) - c') := by
      rw [smul_sub, smul_inv_smul₀ h3.ne']
      rfl
    have e2 : ‖latticePt v z - c‖ - ρ = (3 : ℝ) ^ v * (‖(fun k ↦ (z k : ℝ)) - c'‖ - R) := by
      rw [e, norm_smul, Real.norm_of_nonneg h3.le, mul_sub, mul_div_cancel₀ _ h3.ne']
    rw [e2, abs_mul, abs_of_pos h3, mul_comm, mul_le_mul_iff_left₀ h3]
  -- neighbours
  have hstep (z : Fin d → ℤ) (i : Fin d) (h1 : |‖latticePt v z - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v)
      (h2 : |‖latticePt v (z + Pi.single i 1) - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v) :
      |g (z + Pi.single i 1) - g z| ≤ 2 * (3 ^ d * ((3 : ℝ) ^ (v + 1) * μ)) := by
    have hd1 : ‖latticePt v z - latticePt v (z + Pi.single i 1)‖ ≤ (3 : ℝ) ^ v := by
      rw [latticePt_add, sub_add_cancel_left, norm_neg]
      refine (pi_norm_le_iff_of_nonneg h3.le).2 fun k ↦ ?_
      rcases eq_or_ne k i with rfl | hk
      · simp [latticePt]
      · simp [latticePt, hk, h3.le]
    have hb (z') (hz' : |‖latticePt v z' - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v) (hdd : ‖latticePt v z - latticePt v z'‖ ≤ (3 : ℝ) ^ v) :
        |volumeAverage (cube (latticePt v z) v) u.toFun - g z'| ≤ 3 ^ d * ((3 : ℝ) ^ (v + 1) * μ) := by
      refine (abs_average_sub_le ?_ (hmem z' (hS z' hz'))).trans ?_
      · rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
        refine Metric.ball_subset_ball' ?_
        rw [dist_eq_norm, zpow_add_one₀ three_ne_zero]
        linarith
      · gcongr
        exact hosc z' hz'
    have h4 := hb z h1 (by rw [sub_self, norm_zero]; exact h3.le)
    have h5 := hb _ h2 hd1
    rw [abs_sub_comm] at h5
    linarith [abs_sub_le (g (z + Pi.single i 1)) (volumeAverage (cube (latticePt v z) v) u.toFun) (g z)]
  -- the constant
  have hchain : ∃ b, ∀ z, |‖latticePt v z - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v → |g z - b| ≤
      4 * d * (R + 1) * (2 * (3 ^ d * ((3 : ℝ) ^ (v + 1) * μ))) := by
    by_cases hne : ∃ z₀, |‖latticePt v z₀ - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v
    · obtain ⟨z₀, hz₀⟩ := hne
      exact ⟨g z₀, fun z hz ↦ abs_sub_le_of_near_surface hd (c := c') hR (by positivity)
        (fun z i h1 h2 ↦ hstep z i ((hnear z).1 h1) ((hnear _).1 h2)) ((hnear z).2 hz) ((hnear z₀).2 hz₀)⟩
    · push Not at hne
      exact ⟨0, fun z hz ↦ absurd hz (hne z).not_ge⟩
  obtain ⟨b, hb⟩ := hchain
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ z ∈ nearCells c m j, x ∈ cube (latticePt v z) v → |u.toFun x - g z| ≤
      B * normalizedL2On (cube (latticePt v z) (v + 1)) (fun x ↦ u.toFun x - g z) :=
    (ae_ball_iff (Set.to_countable _)).2 fun z hz ↦ (ae_restrict_iff' (measurableSet_cube _ _)).1 (hB z hz)
  refine ⟨b, ?_⟩
  filter_upwards [hall, Cells.ae_exists_mem_cube (μ := volume) fun n z ↦ by
      rw [IntermittentField.Dimension.cube_eq_ball]; exact (convex_ball _ _).addHaar_frontier volume] with x hx hxz hx1 hx2
  obtain ⟨z, hz⟩ := hxz v
  have h1 := mem_cube_iff_norm_sub_lt.1 hz
  have h2 := abs_le.1 (abs_norm_sub_norm_le (latticePt v z - c) (x - c))
  rw [sub_sub_sub_cancel_right, norm_sub_rev] at h2
  have hzS : |‖latticePt v z - c‖ - ρ| ≤ 1 * (3 : ℝ) ^ v := abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h4 := hx z (hS z hzS) hz
  have h5 : normalizedL2On (cube (latticePt v z) (v + 1)) (fun x ↦ u.toFun x - g z) ≤ (3 : ℝ) ^ (v + 1) * μ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hosc z hzS) (by positivity))
    rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have h6 := hb z hzS
  have h7 := (abs_sub_le (u.toFun x) (g z) b).trans (add_le_add (h4.trans (mul_le_mul_of_nonneg_left h5 hB0)) h6)
  refine h7.trans ?_
  have h8 := zpow_boxScale_le_cell (d := d) (by omega) m
  rw [← hv] at h8
  have h9 : (R + 1) * (3 : ℝ) ^ v ≤ 8 * (3 : ℝ) ^ (-(m : ℤ)) := by
    rw [add_mul, div_mul_cancel₀ _ h3.ne', one_mul]
    linarith [surfaceRadius_le hj]
  have h10 : (3 : ℝ) ^ v ≤ (3 : ℝ) ^ (-(m : ℤ)) := by linarith
  rw [zpow_add_one₀ three_ne_zero]
  calc B * ((3 : ℝ) ^ v * 3 * μ) + 4 * d * (R + 1) * (2 * (3 ^ d * ((3 : ℝ) ^ v * 3 * μ)))
      = 3 * B * (3 : ℝ) ^ v * μ + 24 * d * 3 ^ d * ((R + 1) * (3 : ℝ) ^ v) * μ := by ring
    _ ≤ 3 * B * (3 : ℝ) ^ (-(m : ℤ)) * μ + 24 * d * 3 ^ d * (8 * (3 : ℝ) ^ (-(m : ℤ))) * μ := by gcongr
    _ = _ := by ring

/-- **A patch with energy.** If the cells within `5 · 3^v` of one surface have energy density at most `η`, the energy density of `I` is at most a
constant times `Z⁶ B² (σ̄_{2-m}/σ̄_{v+1}) η`. -/
theorem exists_meanEnergy_le_of_near (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ c : Vec d)
    (m j : ℕ), j ≤ m → cube c (4 - (m : ℤ)) ⊆ cube 0 0 → ∀ Z B η : ℝ, 1 ≤ B → 0 ≤ η →
    1 + homogErrorS (1 / 32) 1 c (2 - (m : ℤ)) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube c (2 - (m : ℤ))) (shellBand ω (2 - (m : ℤ)) 0)) (sigmaBar M (2 - (m : ℤ))) ≤ Z →
    (∀ z ∈ nearCells c m j, 1 + homogErrorS (1 / 32) 1 (latticePt (boxScale d m) z) (boxScale d m + 1) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (shellBand ω (boxScale d m + 1) 0))
        (sigmaBar M (boxScale d m + 1)) ≤ Z) →
    (∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
        |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
          B * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
            volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) →
    (∀ z : Fin d → ℤ, |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m →
      meanEnergy M ω ξ (latticePt (boxScale d m) z) (boxScale d m) ≤ η) →
    meanEnergy M ω ξ c (-(m : ℤ)) ≤ C * Z ^ 6 * B ^ 2 * (sigmaBar M (2 - (m : ℤ)) / sigmaBar M (boxScale d m + 1)) * η := by
  obtain ⟨C, hC, H⟩ := exists_energy_bounds d hd
  refine ⟨C ^ 2 * (3 + 192 * d * 3 ^ d) ^ 2, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
    (one_le_pow₀ (le_add_of_le_of_nonneg (by norm_num) (by positivity))), fun M ω ξ c m j hj hc Z B η hB1 hη hZI hZ hB hE ↦ ?_⟩
  obtain ⟨u, hu, -, hG⟩ := exists_solution M ω ξ
  set v := boxScale d m with hv
  have hσ : 0 < sigmaBar M (v + 1) := (Annealed.sigmaBar M (v + 1)).2
  have hσ' : 0 < sigmaBar M (2 - (m : ℤ)) := (Annealed.sigmaBar M _).2
  have hv3 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  have hsub (z) (hz : z ∈ nearCells c m j) : cube (latticePt v z) (v + 1) ⊆ cube 0 0 :=
    (cube_subset_of_mem_nearCells (by omega) hj hz (by omega)).trans hc
  have hcQ : cube c (2 - (m : ℤ)) ⊆ cube 0 0 := (chainA_cube_subset c (by omega)).trans hc
  set μ := Real.sqrt (C * Z ^ 2 * η / sigmaBar M (v + 1)) with hμ
  obtain ⟨b, hb⟩ := exists_const_near hd hj hc u (B := B) (μ := μ) (by linarith) (Real.sqrt_nonneg _) (fun z hz ↦ by
      have hzn : z ∈ nearCells c m j := abs_norm_sub_radius_le hz (r' := 0) (by simp) (by norm_num)
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hσ, mul_comm]
      refine (H M ω ξ u hu hG _ _ (hsub z hzn) Z (hZ z hzn)).1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact meanEnergy_succ_le hη (hsub z hzn) fun z' hz' ↦ hE z' (abs_norm_sub_radius_le hz hz' (by norm_num)))
    fun z hz ↦ hB z hz (u.restrict (cube_isDomain _ _).1 (hsub z hz))
      (isDivFormWeakSolutionOn_restrict (cube_isDomain _ _).1 (hsub z hz) hu)
  -- the maximum principle
  set ρ := surfaceRadius m j with hρ
  set A := (3 * B + 192 * d * 3 ^ d) * (3 : ℝ) ^ (-(m : ℤ)) * μ with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.sqrt_nonneg _)
  have h1m : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hball : Metric.ball c ρ ⊆ cube 0 0 := by
    refine subset_trans ?_ hc
    rw [IntermittentField.Dimension.cube_eq_ball, show (4 : ℤ) - m = -(m : ℤ) + 4 by ring, zpow_add₀ three_ne_zero]
    refine Metric.ball_subset_ball ((surfaceRadius_le hj).trans ?_)
    rw [show (3 : ℝ) ^ (4 : ℤ) = 81 by norm_num]
    linarith
  have hmax := ae_abs_sub_le_of_near_boundary (surfaceRadius_pos m j) (show ρ - (3 : ℝ) ^ v / 2 < ρ by linarith)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω Metric.isBounded_ball) (u := u.restrict Metric.isOpen_ball hball)
    (isDivFormWeakSolutionOn_restrict Metric.isOpen_ball hball hu) (A := A) (b := b) (by
      filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_ball] with x hx hxb hxc
      exact hx hxc (by rwa [mem_ball_iff_norm] at hxb))
  have hQb : cube c (2 - (m : ℤ)) ⊆ Metric.ball c ρ := by
    rw [IntermittentField.Dimension.cube_eq_ball, show (2 : ℤ) - m = -(m : ℤ) + 2 by ring, zpow_add₀ three_ne_zero]
    refine Metric.ball_subset_ball (le_trans ?_ (le_surfaceRadius m j))
    rw [show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
    linarith
  have hosc := cubeOscillation_le_of_ae (u.memL2.mono_measure (Measure.restrict_mono hcQ le_rfl)) hA0
    (ae_restrict_of_ae_restrict_of_subset hQb hmax)
  have h2 := (H M ω ξ u hu hG c _ hcQ Z hZI).2.1
  rw [show 2 - (m : ℤ) - 2 = -m by ring] at h2
  have h3 : cubeOscillation (cube c (2 - (m : ℤ))) (2 - (m : ℤ)) u.toFun ≤ (3 + 192 * d * 3 ^ d) * B * μ := by
    refine hosc.trans ?_
    have e : (3 : ℝ) ^ (-(2 - (m : ℤ))) * (3 : ℝ) ^ (-(m : ℤ)) = 1 / 9 := by
      rw [← zpow_add₀ three_ne_zero, show -(2 - (m : ℤ)) + -(m : ℤ) = -2 by ring]
      norm_num
    calc (3 : ℝ) ^ (-(2 - (m : ℤ))) * A = ((3 : ℝ) ^ (-(2 - (m : ℤ))) * (3 : ℝ) ^ (-(m : ℤ))) * ((3 * B + 192 * d * 3 ^ d) * μ) := by
          rw [hA]; ring
      _ ≤ 1 * ((3 * B + 192 * d * 3 ^ d * B) * μ) := by
          rw [e]
          refine mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
            (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) one_pos.le
          exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hB1)
      _ = _ := by ring
  have hμ2 : μ ^ 2 = C * Z ^ 2 * η / sigmaBar M (v + 1) := Real.sq_sqrt (by positivity)
  have hosc0 : 0 ≤ cubeOscillation (cube c (2 - (m : ℤ))) (2 - (m : ℤ)) u.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  calc meanEnergy M ω ξ c (-(m : ℤ))
      ≤ C * Z ^ 4 * sigmaBar M (2 - (m : ℤ)) * cubeOscillation (cube c (2 - (m : ℤ))) (2 - (m : ℤ)) u.toFun ^ 2 := h2
    _ ≤ C * Z ^ 4 * sigmaBar M (2 - (m : ℤ)) * ((3 + 192 * d * 3 ^ d) * B * μ) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hμ2]; ring

end ScalarMultifractal.Levels.OneParent
