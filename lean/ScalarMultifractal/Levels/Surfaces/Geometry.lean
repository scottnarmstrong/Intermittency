module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import ScalarMultifractal.Levels.Surfaces.Scales
import AnomalousScaling.Prelim.CountGeo.Family
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Cells
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The surfaces around a cell and their covering boxes (Section 7.2)

For a cell of scale `-m` and centre `c`, `sections/07-levels.tex:38` uses the surfaces
`Σ_j = {|x - c|_∞ = (6 + j/(m+1)) 3^{-m}}`, `1 ≤ j ≤ m`, which enclose `9I` and lie in `27I`. The covering boxes of `Σ_j` are
the closed grid cells of scale `v` which meet it. The neighbourhoods of the surfaces of radius `3 · 3^v`, which contain all the cubes used by the tests, are at
mutual distance at least `√d 3^l̄`.
-/

public section

open Homogenization AnomalousScaling

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ}

/-- The half side `(6 + j/(m+1)) 3^{-m}` of the surface `Σ_j`. -/
@[expose] noncomputable def surfaceRadius (m j : ℕ) : ℝ := (6 + (j : ℝ) / (m + 1)) * (3 : ℝ) ^ (-(m : ℤ))

/-- The surface `Σ_j` around the cell of scale `-m` and centre `c`. -/
@[expose] noncomputable def surface (c : Vec d) (m j : ℕ) : Set (Vec d) := Metric.sphere c (surfaceRadius m j)

/-- The indices of the covering boxes of `Σ_j`: the closed grid cells of scale `v` which meet `Σ_j`. -/
@[expose] noncomputable def coveringBoxes (c : Vec d) (m j : ℕ) : Set (Fin d → ℤ) :=
  {z | (closure (cube (latticePt (boxScale d m) z) (boxScale d m)) ∩ surface c m j).Nonempty}

/-- The closed neighbourhood of `Σ_j` of radius `3 · 3^v`. -/
@[expose] noncomputable def surfaceNhd (c : Vec d) (m j : ℕ) : Set (Vec d) :=
  {x | |‖x - c‖ - surfaceRadius m j| ≤ 3 * (3 : ℝ) ^ boxScale d m}

theorem mem_surfaceNhd {c x : Vec d} {m j : ℕ} :
    x ∈ surfaceNhd c m j ↔ |‖x - c‖ - surfaceRadius m j| ≤ 3 * (3 : ℝ) ^ boxScale d m := Iff.rfl

theorem isClosed_surfaceNhd (c : Vec d) (m j : ℕ) : IsClosed (surfaceNhd c m j) :=
  isClosed_le (by fun_prop) continuous_const

theorem surfaceRadius_pos (m j : ℕ) : 0 < surfaceRadius m j := by
  unfold surfaceRadius
  positivity

theorem le_surfaceRadius (m j : ℕ) : 6 * (3 : ℝ) ^ (-(m : ℤ)) ≤ surfaceRadius m j := by
  unfold surfaceRadius
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem surfaceRadius_le {m j : ℕ} (hj : j ≤ m) : surfaceRadius m j ≤ 7 * (3 : ℝ) ^ (-(m : ℤ)) := by
  have h : (j : ℝ) / (m + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  unfold surfaceRadius
  gcongr
  linarith

/-- The boxes are small: `2000 · 3^v ≤ 3^{-m}`. -/
theorem zpow_boxScale_le_cell (hd : 1 ≤ d) (m : ℕ) : 2000 * (3 : ℝ) ^ boxScale d m ≤ (3 : ℝ) ^ (-(m : ℤ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (3 : ℝ) ^ boxScale d m ≤ (3 : ℝ) ^ testCutoff d m := zpow_le_zpow_right₀ (by norm_num) (boxScale_le d m)
  have h2 : (1 : ℝ) ≤ d * (m + 1) := one_le_mul_of_one_le_of_one_le hd' (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h3 : (0 : ℝ) < (3 : ℝ) ^ testCutoff d m := by positivity
  nlinarith [zpow_testCutoff_le hd m, mul_le_mul_of_nonneg_right h2 h3.le]

theorem norm_sub_le_of_mem_coveringBoxes {c : Vec d} {m j : ℕ} {z : Fin d → ℤ} (hz : z ∈ coveringBoxes c m j) :
    |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ (3 : ℝ) ^ boxScale d m / 2 := by
  obtain ⟨p, hp, hp'⟩ := hz
  rw [IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hp
  rw [surface, mem_sphere_iff_norm] at hp'
  rw [← hp', show latticePt (boxScale d m) z - c = (latticePt (boxScale d m) z - p) + (p - c) by abel]
  rw [abs_le]
  have h1 := norm_add_le (latticePt (boxScale d m) z - p) (p - c)
  have h2 := norm_sub_le ((latticePt (boxScale d m) z - p) + (p - c)) (latticePt (boxScale d m) z - p)
  rw [add_sub_cancel_left] at h2
  rw [norm_sub_rev] at hp
  constructor <;> linarith

/-- A ball around the centre of a covering box is in the neighbourhood of the surface. -/
theorem closedBall_subset_surfaceNhd {c : Vec d} {m j : ℕ} {z : Fin d → ℤ} (hz : z ∈ coveringBoxes c m j) {s : ℝ}
    (hs : s ≤ 5 / 2 * (3 : ℝ) ^ boxScale d m) :
    Metric.closedBall (latticePt (boxScale d m) z) s ⊆ surfaceNhd c m j := by
  intro x hx
  have h := abs_le.1 (norm_sub_le_of_mem_coveringBoxes hz)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h1 := abs_le.1 ((abs_norm_sub_norm_le (x - c) (latticePt (boxScale d m) z - c)).trans_eq
    (by rw [sub_sub_sub_cancel_right]))
  exact mem_surfaceNhd.2 <| abs_le.2 ⟨by linarith [h.1, h1.1], by linarith [h.2, h1.2]⟩

/-- The triple of a covering box is contained in `27I`. -/
theorem cube_subset_of_mem_coveringBoxes (hd : 1 ≤ d) {c : Vec d} {m j : ℕ} (hj : j ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ coveringBoxes c m j) :
    cube (latticePt (boxScale d m) z) (boxScale d m + 1) ⊆ cube c (3 - (m : ℤ)) := by
  rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
  refine Metric.ball_subset_ball' ?_
  have h := (abs_le.1 (norm_sub_le_of_mem_coveringBoxes hz)).2
  rw [dist_eq_norm, zpow_add_one₀ (by norm_num), show (3 : ℤ) - m = -(m : ℤ) + 3 by ring, zpow_add₀ (by norm_num)]
  have h1 := zpow_boxScale_le_cell hd m
  have h2 := surfaceRadius_le hj
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
  have h4 : (3 : ℝ) ^ (3 : ℤ) = 27 := by norm_num
  rw [h4]
  linarith

/-- The neighbourhoods of different surfaces are at distance at least `√d 3^l̄`. -/
theorem le_vecNorm_sub_of_mem_surfaceNhd (hd : 1 ≤ d) {c : Vec d} {m i j : ℕ} (hij : i < j) {x x' : Vec d}
    (hx : x ∈ surfaceNhd c m i) (hx' : x' ∈ surfaceNhd c m j) :
    √d * (3 : ℝ) ^ testCutoff d m ≤ Book.Ch02.vecNorm (x - x') := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans ?_ (norm_le_vecNorm _)
  have h1 := (abs_le.1 (mem_surfaceNhd.1 hx)).2
  have h2 := (abs_le.1 (mem_surfaceNhd.1 hx')).1
  have h3 := norm_sub_norm_le (x' - c) (x - c)
  rw [sub_sub_sub_cancel_right, norm_sub_rev x' x] at h3
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4 : (3 : ℝ) ^ (-(m : ℤ)) / (m + 1) ≤ surfaceRadius m j - surfaceRadius m i := by
    have : surfaceRadius m j - surfaceRadius m i = ((j : ℝ) - i) * ((3 : ℝ) ^ (-(m : ℤ)) / (m + 1)) := by
      unfold surfaceRadius
      ring
    rw [this]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h5 : 2000 * d * (3 : ℝ) ^ testCutoff d m ≤ (3 : ℝ) ^ (-(m : ℤ)) / (m + 1) := by
    rw [le_div_iff₀ hm]
    exact (by ring : _ = _).trans_le (zpow_testCutoff_le hd m)
  have h6 : (3 : ℝ) ^ boxScale d m ≤ (3 : ℝ) ^ testCutoff d m := zpow_le_zpow_right₀ (by norm_num) (boxScale_le d m)
  have h7 : √(d : ℝ) ≤ d := Real.sqrt_le_self_iff.2 (.inr hd')
  have h8 : (0 : ℝ) < (3 : ℝ) ^ testCutoff d m := by positivity
  have h9 := mul_le_mul_of_nonneg_right h7 h8.le
  have h10 := mul_le_mul_of_nonneg_right hd' h8.le
  linarith

/-- A point close to `Σ_j` is in the ball of radius `14/27 · 3^v` of a covering box. -/
theorem exists_mem_coveringBoxes (hd : 1 ≤ d) {c : Vec d} {m j : ℕ} {x : Vec d}
    (h1 : surfaceRadius m j - (3 : ℝ) ^ boxScale d m / 54 < ‖x - c‖) (h2 : ‖x - c‖ ≤ surfaceRadius m j) :
    ∃ z ∈ coveringBoxes c m j, x ∈ Metric.ball (latticePt (boxScale d m) z) (14 / 27 * (3 : ℝ) ^ boxScale d m) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ boxScale d m := by positivity
  have hx : 0 < ‖x - c‖ := by linarith [le_surfaceRadius m j, zpow_boxScale_le_cell hd m]
  set ρ := surfaceRadius m j
  let p : Vec d := c + (ρ / ‖x - c‖) • (x - c)
  have hp : ‖p - c‖ = ρ := by
    rw [add_sub_cancel_left, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hx.ne', Real.norm_eq_abs,
      abs_of_pos (surfaceRadius_pos m j)]
  have hxp : ‖x - p‖ = ρ - ‖x - c‖ := by
    have : x - p = (1 - ρ / ‖x - c‖) • (x - c) := by
      simp only [p, sub_smul, one_smul]
      abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 ((one_le_div hx).2 h2))]
    field_simp
    ring
  obtain ⟨z, hz⟩ := IntermittentField.quenched_round p (boxScale d m)
  refine ⟨z, ⟨p, ?_, mem_sphere_iff_norm.2 hp⟩, ?_⟩
  · rwa [IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm]
  · rw [Metric.mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub x p (latticePt (boxScale d m) z)
    linarith

/-- A ball of radius `s ≥ 3^{k+1}` contains at most `(3 s / 3^k)^d` points of `3^k ℤ^d`. -/
theorem exists_finset_latticePt (c : Vec d) (k : ℤ) {s : ℝ} (hs : 3 * (3 : ℝ) ^ k ≤ s) :
    ∃ F : Finset (Fin d → ℤ), (∀ z : Fin d → ℤ, ‖latticePt k z - c‖ ≤ s → z ∈ F) ∧
      (F.card : ℝ) ≤ (3 * s / 3 ^ k) ^ d := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h1 : 3 ≤ s / 3 ^ k := (le_div_iff₀ h3).2 hs
  obtain ⟨F, hcard, hF⟩ := exists_finset_lattice_near 0 c h3 ⌈s / 3 ^ k⌉₊
  refine ⟨F, fun z hz ↦ hF z ?_, ?_⟩
  · rw [zero_add]
    exact hz.trans ((div_le_iff₀' h3).1 (Nat.le_ceil _))
  · rw [hcard, mul_div_assoc]
    push_cast
    gcongr
    linarith [Nat.ceil_lt_add_one (zero_le_three.trans h1)]

/-- There are at most `(C_d (m+1)⁷)^d` covering boxes. -/
theorem exists_finset_coveringBoxes (hd : 1 ≤ d) (c : Vec d) {m j : ℕ} (hj : j ≤ m) :
    ∃ F : Finset (Fin d → ℤ), coveringBoxes c m j ⊆ F ∧ (F.card : ℝ) ≤ (432000 * d * ((m : ℝ) + 1) ^ 7) ^ d := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ boxScale d m := by positivity
  have h4 := zpow_boxScale_le_cell hd m
  obtain ⟨F, hF, hcard⟩ := exists_finset_latticePt c (boxScale d m) (s := 8 * (3 : ℝ) ^ (-(m : ℤ))) (by linarith)
  refine ⟨F, fun z hz ↦ hF z ?_, hcard.trans ?_⟩
  · linarith [(abs_le.1 (norm_sub_le_of_mem_coveringBoxes hz)).2, surfaceRadius_le hj]
  · have h := zpow_neg_sub_boxScale_le hd m
    rw [zpow_sub₀ (by norm_num)] at h
    gcongr
    calc 3 * (8 * (3 : ℝ) ^ (-(m : ℤ))) / 3 ^ boxScale d m = 24 * ((3 : ℝ) ^ (-(m : ℤ)) / 3 ^ boxScale d m) := by ring
      _ ≤ 24 * (18000 * d * ((m : ℝ) + 1) ^ 7) := by gcongr
      _ = _ := by ring

theorem finite_coveringBoxes (hd : 1 ≤ d) (c : Vec d) {m j : ℕ} (hj : j ≤ m) : (coveringBoxes c m j).Finite := by
  obtain ⟨F, hF, -⟩ := exists_finset_coveringBoxes hd c hj
  exact F.finite_toSet.subset hF

end ScalarMultifractal.Levels.Surfaces
