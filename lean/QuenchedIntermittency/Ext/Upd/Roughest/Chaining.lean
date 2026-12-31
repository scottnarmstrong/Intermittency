module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.cubeFaceGrad
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Ext.IncUpper.Cover
import IntermittentField.Ext.IncUpper.Local
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Split.Start.Geom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Hölder continuity from the decay of the face gradients

The chaining argument of `sections/11-large.tex:16-20`. A power bound for the
face gradients on all lattice cells of the central ninth controls the
oscillation on each cell, then the distance from a value to the cell means
along the nested cells, and finally the increments. The closures of two cells
with adjacent indices contain the midpoint of their centres, so two steps
suffice. An exponent above one forces the function to be constant.
-/

public section

open Filter Topology MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The depth moments of a lattice cell in the central ninth inherit the
uniform bound of the face gradients. -/
private theorem qirough_faceMoment_le {u : Vec d → ℝ} {F : ℤ → ℝ}
    (hF : ∀ m : ℤ, m ≤ -2 → ∀ y ∈ cellIndex d m (-2),
      vecNorm (cubeFaceGrad (latticePt m y) m u) ≤ F m)
    {m : ℤ} (hm : m ≤ -2) {y : Fin d → ℤ} (hy : y ∈ cellIndex d m (-2)) (j : ℕ) :
    exoscMoment u (latticePt m y) m 2 j ^ (1 / 2 : ℝ) ≤ F (m - j) := by
  have hmj : m - (j : ℤ) ≤ m := by omega
  have hcell (R : TriadicCube d) (hR : R ∈ descendantsAtDepth (originCube d m) j) :
      vecNorm (cubeFaceGrad (latticePt m y + latticePt R.scale R.index) R.scale u) ≤ F (m - j) := by
    have hs : R.scale = m - j := scale_eq_sub_of_mem_descendantsAtDepth hR
    have hR' : latticePt R.scale R.index ∈ cube (0 : Vec d) m := by
      rw [cube_zero_eq]
      refine openCubeSet_subset_of_mem_descendantsAtDepth hR ?_
      rw [openCubeSet_eq_cube]
      change latticePt R.scale R.index ∈ cube (latticePt R.scale R.index) R.scale
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
      positivity
    rw [hs] at hR' ⊢
    let q := latticePt m y + latticePt (m - j) R.index
    have hq : latticePt (m - j) (cellOf (m - j) q) = q := by
      rw [gnsplit_latticePt_cellOf_add hmj, gnsplit_cellOf_latticePt]
    have hqm : q ∈ cube (latticePt m y) m := by
      rw [mem_cube_iff_norm_sub_lt] at hR' ⊢
      simpa only [q, add_sub_cancel_left, sub_zero] using hR'
    have h := hF (m - j) (by omega) _
      (gndesc_cellOf_mem (by omega) (quenched_cells_subset hm hy hqm))
    rwa [hq] at h
  have hF0 : 0 ≤ F (m - j) := by
    obtain ⟨R, hR⟩ := descendantsAtDepth_nonempty (originCube d m) j
    exact (vecNorm_nonneg _).trans (hcell R hR)
  have hbound : exoscMoment u (latticePt m y) m 2 j ≤ F (m - j) ^ (2 : ℝ) := by
    unfold exoscMoment
    exact (descendantsAverage_le_descendantsAverage _ _ fun R hR ↦
      Real.rpow_le_rpow (vecNorm_nonneg _) (hcell R hR) (by norm_num)).trans_eq
        (descendantsAverage_const_eq _ _ _)
  have h0 : 0 ≤ exoscMoment u (latticePt m y) m 2 j :=
    descendantsAverage_nonneg _ _ _ fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  refine (Real.rpow_le_rpow h0 hbound (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul hF0]
  norm_num

/-- Uniform decay of the face gradients gives the same decay of the cell oscillations. -/
private theorem qirough_oscillation_le {u : Vec d → ℝ} (hu : Continuous u) {α B : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B)
    (hF : ∀ m : ℤ, m ≤ -2 → ∀ y ∈ cellIndex d m (-2),
      vecNorm (cubeFaceGrad (latticePt m y) m u) ≤ B * ((3 : ℝ) ^ m) ^ (α - 1)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ m : ℤ, m ≤ -2 → ∀ y ∈ cellIndex d m (-2),
      normalizedL2On (cube (latticePt m y) m)
        (fun x ↦ u x - volumeAverage (cube (latticePt m y) m) u) ≤ E * ((3 : ℝ) ^ m) ^ α := by
  obtain ⟨C, hC, H⟩ := incUpper_oscillation_le_faceMoment d
  let r : ℝ := (3 : ℝ) ^ (-α)
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hα])
  have hr : 0 < 1 - r := sub_pos.2 hr1
  refine ⟨C * B * (1 - r)⁻¹, by positivity, fun m hm y hy ↦ ?_⟩
  have hL : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  let A : ℝ := B * ((3 : ℝ) ^ m) ^ (α - 1)
  have hA : 0 ≤ A := by positivity
  have hterm (j : ℕ) : (3 : ℝ) ^ (-(j : ℤ)) *
      exoscMoment u (latticePt m y) m 2 (0 + j) ^ (1 / 2 : ℝ) ≤ A * r ^ j := by
    rw [zero_add]
    refine (mul_le_mul_of_nonneg_left (qirough_faceMoment_le hF hm hy j)
      (by positivity)).trans_eq ?_
    have h3 : (0 : ℝ) < 3 := by norm_num
    have hp : (3 : ℝ) ^ (-(j : ℤ)) * ((3 : ℝ) ^ (m - (j : ℤ))) ^ (α - 1) =
        ((3 : ℝ) ^ m) ^ (α - 1) * r ^ j := by
      dsimp only [r]
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul h3.le, ← Real.rpow_mul h3.le, ← Real.rpow_mul h3.le,
        ← Real.rpow_add h3, ← Real.rpow_add h3]
      congr 1
      push_cast
      ring
    dsimp only [A]
    rw [mul_left_comm, hp, mul_assoc]
  have hsum : ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) *
      exoscMoment u (latticePt m y) m 2 (0 + j) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (A * (1 - r)⁻¹) := by
    refine (ENNReal.tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hterm j)).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left A), tsum_mul_left,
      tsum_geometric_of_lt_one hr0.le hr1]
  have h := (H u hu (latticePt m y) m 2 le_rfl 0 (by omega)).trans (mul_le_mul' le_rfl hsum)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine h.trans_eq ?_
  dsimp only [A]
  rw [Real.rpow_sub_one hL.ne']
  field_simp

/-- Chaining: on the closure of each cell the function is close to its mean. -/
private theorem qirough_sub_mean_le {u : Vec d → ℝ} (hu : Continuous u) {α B : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B)
    (hF : ∀ m : ℤ, m ≤ -2 → ∀ y ∈ cellIndex d m (-2),
      vecNorm (cubeFaceGrad (latticePt m y) m u) ≤ B * ((3 : ℝ) ^ m) ^ (α - 1)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ m : ℤ, m ≤ -2 → ∀ y ∈ cellIndex d m (-2),
      ∀ x ∈ closure (cube (latticePt m y) m),
        |volumeAverage (cube (latticePt m y) m) u - u x| ≤ E * ((3 : ℝ) ^ m) ^ α := by
  obtain ⟨E, hE, HE⟩ := qirough_oscillation_le hu hα hB hF
  let r : ℝ := (3 : ℝ) ^ (-α)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hα])
  have hr : 0 < 1 - r := sub_pos.2 hr1
  refine ⟨Real.sqrt (3 ^ d) * E * (1 - r)⁻¹, by positivity, fun m hm y hy ↦ ?_⟩
  refine closure_minimal (fun x hx ↦ ?_)
    (isClosed_le (continuous_const.sub hu).abs continuous_const)
  let f (i : ℕ) := volumeAverage (cube (latticePt (m - i) (cellOf (m - i) x)) (m - i)) u
  have hstep (i : ℕ) : dist (f i) (f (i + 1)) ≤
      (Real.sqrt (3 ^ d) * E * ((3 : ℝ) ^ m) ^ α) * r ^ i := by
    have hsub := incUpper_child_subset (m - i) x
    have h := incUpper_mean_sub_le hu (c' := latticePt (m - i) (cellOf (m - i) x))
      (n := m - i - 1) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h
    have hx' := gndesc_cellOf_mem (n := m - i) (by omega) (quenched_cells_subset hm hy hx)
    have hpow : ((3 : ℝ) ^ (m - (i : ℤ))) ^ α = ((3 : ℝ) ^ m) ^ α * r ^ i := by
      dsimp only [r]
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [dist_comm, Real.dist_eq]
    simp only [f, Nat.cast_add, Nat.cast_one, ← sub_sub]
    refine (h.trans (mul_le_mul_of_nonneg_left (HE _ (by omega) _ hx')
      (Real.sqrt_nonneg _))).trans_eq ?_
    rw [hpow]
    ring
  have h := dist_le_of_le_geometric_of_tendsto₀ r _ hr1 hstep (incUpper_mean_tendsto hu m x)
  simp only [f, Nat.cast_zero, sub_zero, cellOf_eq_of_mem hx, Real.dist_eq] at h
  change |volumeAverage (cube (latticePt m y) m) u - u x| ≤ _
  refine h.trans_eq ?_
  ring

/-- A power bound for the face gradients on the lattice cells of the central
ninth gives Hölder continuity on its closure, with the same exponent. -/
theorem qirough_holder_of_faceGrad {u : Vec d → ℝ} (hu : Continuous u) {α B : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B)
    (hF : ∀ m : ℤ, m ≤ -2 → ∀ y ∈ cellIndex d m (-2),
      vecNorm (cubeFaceGrad (latticePt m y) m u) ≤ B * ((3 : ℝ) ^ m) ^ (α - 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closure (cube (0 : Vec d) (-2)), ∀ z ∈ closure (cube (0 : Vec d) (-2)),
      |u x - u z| ≤ K * ‖x - z‖ ^ α := by
  obtain ⟨E, hE, HE⟩ := qirough_sub_mean_le hu hα hB hF
  refine ⟨4 * E * 3 ^ α, by positivity, ?_⟩
  suffices H : ∀ x ∈ cube (0 : Vec d) (-2), ∀ z ∈ cube (0 : Vec d) (-2),
      |u x - u z| ≤ 4 * E * 3 ^ α * ‖x - z‖ ^ α by
    have hcont : Continuous fun x : Vec d ↦ ‖x‖ ^ α :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hα.le
    intro x hx
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_le (continuous_const.sub hu).abs
      (continuous_const.mul (hcont.comp (continuous_const.sub continuous_id))))
    exact closure_minimal (fun x hx ↦ H x hx z hz) (isClosed_le (hu.sub continuous_const).abs
      (continuous_const.mul (hcont.comp (continuous_id.sub continuous_const)))) hx
  intro x hx z hz
  rcases eq_or_ne x z with rfl | hne
  · rw [sub_self, abs_zero]; positivity
  have hρ : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hρ (by norm_num : (1 : ℝ) < 3)
  have hρ' : ‖x - z‖ < (3 : ℝ) ^ (-2 : ℤ) := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero] at hx hz
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hx hz).trans_eq (add_halves _))
  have hnm : n < -2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (hn.trans_lt hρ')
  let m := n + 1
  have hm : m ≤ -2 := by omega
  have hL : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  let c (a : Vec d) := latticePt m (cellOf m a)
  have hround (a : Vec d) : ‖a - c a‖ ≤ (3 : ℝ) ^ m / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h := abs_sub_round (a i / (3 : ℝ) ^ m)
    have e : (a - c a) i = (3 : ℝ) ^ m * (a i / (3 : ℝ) ^ m - round (a i / (3 : ℝ) ^ m)) := by
      simp only [Pi.sub_apply, c, latticePt, cellOf, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hL]
    linarith only [mul_le_mul_of_nonneg_left h hL.le]
  have hcc : ‖c x - c z‖ ≤ (3 : ℝ) ^ m := by
    have hlt : ‖c x - c z‖ < 2 * (3 : ℝ) ^ m := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (c x) x (c z)
      have h2 := norm_sub_le_norm_sub_add_norm_sub x z (c z)
      have h3 := hround x
      rw [norm_sub_rev] at h3
      have h4 : ‖x - z‖ < (3 : ℝ) ^ m := hn'
      linarith only [h1, h2, h3, h4, hround z]
    refine (pi_norm_le_iff_of_nonneg hL.le).2 fun i ↦ ?_
    have hi := (norm_le_pi_norm _ i).trans_lt hlt
    have e : (c x - c z) i = (3 : ℝ) ^ m * ((cellOf m x i - cellOf m z i : ℤ) : ℝ) := by
      simp only [Pi.sub_apply, c, latticePt, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hL] at hi ⊢
    have hi' : |((cellOf m x i - cellOf m z i : ℤ) : ℝ)| < 2 := by
      rw [mul_comm] at hi
      exact lt_of_mul_lt_mul_right hi hL.le
    have hint : |cellOf m x i - cellOf m z i| < 2 := by exact_mod_cast hi'
    exact mul_le_of_le_one_right hL.le (by exact_mod_cast Int.lt_add_one_iff.1 hint)
  let w : Vec d := (1 / 2 : ℝ) • (c x + c z)
  have hw (a b : Vec d) : (1 / 2 : ℝ) • (a + b) - a = (1 / 2 : ℝ) • (b - a) := by
    module
  have hwx : ‖w - c x‖ ≤ (3 : ℝ) ^ m / 2 := by
    rw [hw, norm_smul, norm_sub_rev]
    norm_num
    linarith only [hcc]
  have hwz : ‖w - c z‖ ≤ (3 : ℝ) ^ m / 2 := by
    dsimp only [w]
    rw [add_comm, hw, norm_smul]
    norm_num
    linarith only [hcc]
  have hosc (a : Vec d) (ha : a ∈ cube (0 : Vec d) (-2)) (b : Vec d)
      (hb : ‖b - c a‖ ≤ (3 : ℝ) ^ m / 2) :
      |volumeAverage (cube (c a) m) u - u b| ≤ E * ((3 : ℝ) ^ m) ^ α := by
    refine HE m hm _ (gndesc_cellOf_mem hm ha) b ?_
    rw [Dimension.closure_cube_eq, mem_closedBall_iff_norm]
    exact hb
  have h1 := abs_le.1 (hosc x hx x (hround x))
  have h2 := abs_le.1 (hosc x hx w hwx)
  have h3 := abs_le.1 (hosc z hz z (hround z))
  have h4 := abs_le.1 (hosc z hz w hwz)
  have hfour : |u x - u z| ≤ 4 * (E * ((3 : ℝ) ^ m) ^ α) :=
    abs_le.2 ⟨by linarith only [h1.2, h2.1, h3.1, h4.2], by linarith only [h1.1, h2.2, h3.2, h4.1]⟩
  have hpow : ((3 : ℝ) ^ m) ^ α ≤ 3 ^ α * ‖x - z‖ ^ α := by
    rw [← Real.mul_rpow (by norm_num) hρ.le]
    refine Real.rpow_le_rpow hL.le ?_ hα.le
    dsimp only [m]
    rw [zpow_add_one₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left hn (by norm_num)
  refine hfour.trans ?_
  have h := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 * E)
  linarith only [h]

omit [NeZero d] in
/-- A Hölder bound with an exponent above one forces constancy on the open central ninth. -/
theorem qirough_constant_of_holder_gt_one {u : Vec d → ℝ} {α K : ℝ} (hα : 1 < α)
    (hH : ∀ x ∈ cube (0 : Vec d) (-2), ∀ z ∈ cube (0 : Vec d) (-2),
      |u x - u z| ≤ K * ‖x - z‖ ^ α) :
    ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), u x = a := by
  have hopen : IsOpen (cube (0 : Vec d) (-2)) := by
    rw [Dimension.cube_eq_ball]; exact Metric.isOpen_ball
  have hconn : IsPreconnected (cube (0 : Vec d) (-2)) := by
    rw [Dimension.cube_eq_ball]; exact (convex_ball _ _).isPreconnected
  have hderiv : ∀ x ∈ cube (0 : Vec d) (-2), HasFDerivAt u (0 : Vec d →L[ℝ] ℝ) x := by
    intro x hx
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hlim : Tendsto (fun z : Vec d ↦ K * ‖z - x‖ ^ (α - 1)) (𝓝 x) (𝓝 0) := by
      have hc : Continuous fun z : Vec d ↦ K * ‖z - x‖ ^ (α - 1) :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
          fun _ ↦ Or.inr (sub_nonneg.2 hα.le))
      simpa [Real.zero_rpow (sub_pos.2 hα).ne'] using hc.tendsto x
    filter_upwards [hopen.mem_nhds hx, hlim.eventually_lt_const hε] with z hz hzε
    simp only [zero_apply, sub_zero, Real.norm_eq_abs]
    refine (hH z hz x hx).trans ?_
    rcases (norm_nonneg (z - x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith only [hα]), mul_zero, mul_zero]
    · rw [show ‖z - x‖ ^ α = ‖z - x‖ ^ (α - 1) * ‖z - x‖ by
        rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne'], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hzε.le h0.le
  exact hopen.exists_is_const_of_fderiv_eq_zero hconn
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv x hx).fderiv)

end QuenchedIntermittency
