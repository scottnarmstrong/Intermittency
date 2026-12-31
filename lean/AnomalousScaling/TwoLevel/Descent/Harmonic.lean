module

public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorHess

/-!
# Excess decay of harmonic functions at the rate `3^{-k}`

The proof of AZ Lemma `l.two.descent` (`sections/09-two-levels.tex:339`) uses harmonic decay with
the full factor `3^{-k}`, which beats `ϑ^k` for `ϑ > 1/3`. It follows from the interior Lipschitz
bound of the gradient of a harmonic function (ABK's `interiorGradLipschitz_le_l2dev`).
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Homogenization.Book.Ch01 (meanSquareDeviationOn)

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The excess is invariant under translations. -/
theorem descent_excess_translate (x : Vec d) (k : ℤ) (f : Vec d → ℝ) :
    affineExcessRaw (cube 0 k) (fun y ↦ f (y + x)) = affineExcessRaw (cube x k) f := by
  have hdist (c : ℝ) (g : Vec d) : affineDistOn (cube x k) f c g =
      affineDistOn (cube 0 k) (fun y ↦ f (y + x)) (c + vecDot g x) g := by
    have hpre := preimage_rigid_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) x 0 k
    rw [add_zero, compare_rotCube_one] at hpre
    have h := volumeAverage_comp_rigid (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) x (cube x k)
      fun z ↦ (f z - affineEval c g z) ^ 2
    rw [hpre] at h
    have hone (y : Vec d) : matVecMul (1 : Mat d) (y + x) = y + x := Matrix.one_mulVec _
    have haff (y : Vec d) : affineEval c g (y + x) = affineEval (c + vecDot g x) g y := by
      have : vecDot g (y + x) = vecDot g y + vecDot g x := dotProduct_add _ _ _
      simp only [affineEval, this]
      ring
    simp only [hone, haff] at h
    exact congrArg Real.sqrt h.symm
  unfold affineExcessRaw
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨c, g⟩, rfl⟩
    refine ⟨(c - vecDot g x, g), ?_⟩
    change affineDistOn (cube x k) f (c - vecDot g x) g = _
    rw [hdist, sub_add_cancel]
  · rintro _ ⟨⟨c, g⟩, rfl⟩
    exact ⟨(c + vecDot g x, g), (hdist c g).symm⟩

private theorem descent_mem_cube {z y : Vec d} {n : ℤ} :
    y ∈ cube z n ↔ ∀ i, |y i - z i| < (3 : ℝ) ^ n / 2 := by
  rw [chain_cube_eq_pi, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mem_Ioo, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- The sup distance is at most the Euclidean distance. -/
private theorem descent_sup_le (a b : Vec d) (i : Fin d) : |a i - b i| ≤ ‖toEuc a - toEuc b‖ := by
  rw [← map_sub]
  exact le_trans (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (a - b) i)
    (norm_le_norm_toEuc (a - b))

private theorem descent_cube_subset_ball {z y : Vec d} {j : ℤ} (hy : y ∈ cube z j) :
    ‖toEuc y - toEuc z‖ ≤ d * ((3 : ℝ) ^ j / 2) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ j / 2 := by positivity
  rw [← map_sub]
  refine (norm_toEuc_le (y - z)).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (Nat.cast_nonneg _))
  · rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith only [h1]
  · exact (pi_norm_le_iff_of_nonneg h3.le).2 fun i ↦ by
      rw [Real.norm_eq_abs, Pi.sub_apply]
      exact (descent_mem_cube.1 hy i).le

/-- A second order Taylor bound on a cube well inside the cube of harmonicity. -/
private theorem descent_harmonic_taylor (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ (z : Vec d) (n : ℤ) (k : ℕ), k₀ ≤ k → ∀ w : Vec d → ℝ,
      HarmonicOnNhd (w ∘ toEuc.symm) (toEuc '' cube z n) →
      MemLp w 2 (volume.restrict (cube z n)) →
      ∃ (c : ℝ) (g : Vec d), ∀ y ∈ cube z (n - k),
        |w y - affineEval c g y| ≤
          C * ((3 : ℝ) ^ (-(k : ℤ))) ^ 2 * normalizedL2On (cube z n) w := by
  obtain ⟨C, hC, H⟩ := interiorGradLipschitz_le_l2dev d
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (4 * (d : ℝ)) (by norm_num : (1 : ℝ) < 3)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set V : ℝ := ((3 : ℝ) ^ k₀) ^ d with hV
  have hV0 : 0 < V := by positivity
  refine ⟨4 * (d : ℝ) ^ 2 * C * Real.sqrt V, by positivity, k₀, fun z n k hk w hharm hw ↦ ?_⟩
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  set x : EuclideanSpace ℝ (Fin d) := toEuc z with hx
  set u : EuclideanSpace ℝ (Fin d) → ℝ := w ∘ toEuc.symm with hu
  set r : ℝ := (3 : ℝ) ^ n / 4 with hr
  have hr0 : 0 < r := by positivity
  -- the ball of harmonicity lies in the cube
  have hball (ρ : ℝ) (hρ : ρ ≤ (3 : ℝ) ^ n / 2) (a : Vec d) (ha : ‖toEuc a - x‖ < ρ) :
      a ∈ cube z n :=
    descent_mem_cube.2 fun i ↦ (descent_sup_le a z i).trans_lt (ha.trans_le hρ)
  have hharm' : HarmonicOnNhd u (Metric.ball x ((3 : ℝ) ^ n / 2)) := by
    refine hharm.mono fun p hp ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hp
    exact ⟨toEuc.symm p, hball _ le_rfl _ (by rwa [toEuc.apply_symm_apply]),
      toEuc.apply_symm_apply p⟩
  -- the mean square over the ball is controlled by that over the cube
  have hBsub : euclideanBall z r ⊆ cube z n := fun a ha ↦ by
    rw [← mem_euclideanBall_toEuc_iff a z hr0, Metric.mem_ball, dist_eq_norm] at ha
    exact hball r (by rw [hr]; linarith only [h3n]) a ha
  have hsmall : cube z (n - k₀) ⊆ euclideanBall z r := fun a ha ↦ by
    rw [← mem_euclideanBall_toEuc_iff a z hr0, Metric.mem_ball, dist_eq_norm]
    refine (descent_cube_subset_ball ha).trans_lt ?_
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, hr, div_div, mul_div_assoc',
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := mul_lt_mul_of_pos_left hk₀ h3n
    have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ k₀ := by positivity
    linarith only [this, h0]
  have hfin : volume (cube z n) ≠ ⊤ := (isBox_cube z n).isBounded.measure_lt_top.ne
  have hcubepos : 0 < (volume (cube z (n - k₀))).toReal := by
    rw [chain_volume_cube]
    positivity
  have hBfin : volume (euclideanBall z r) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hBsub)
  have hBvol : (volume (cube z (n - k₀))).toReal ≤ (volume (euclideanBall z r)).toReal :=
    ENNReal.toReal_mono hBfin (measure_mono hsmall)
  have hmsd : meanSquareDeviationOn (euclideanBall (toEuc.symm x) r) (u ∘ toEuc) 0 ≤
      V * normalizedL2On (cube z n) w ^ 2 := by
    have hzx : toEuc.symm x = z := toEuc.symm_apply_apply z
    have huw : u ∘ toEuc = w := funext fun a ↦ congrArg w (toEuc.symm_apply_apply a)
    rw [hzx, huw, normalizedL2On_sq]
    simp only [meanSquareDeviationOn, sub_zero, volumeAverage]
    have hint : IntegrableOn (fun a ↦ w a ^ 2) (cube z n) := hw.integrable_sq
    have hI : ∫ a in euclideanBall z r, w a ^ 2 ≤ ∫ a in cube z n, w a ^ 2 :=
      setIntegral_mono_set hint (.of_forall fun _ ↦ sq_nonneg _)
        (LE.le.eventuallyLE hBsub)
    have hinv : ((volume (euclideanBall z r)).toReal)⁻¹ ≤
        V * ((volume (cube z n)).toReal)⁻¹ := by
      refine (inv_anti₀ hcubepos hBvol).trans_eq ?_
      rw [chain_volume_cube, chain_volume_cube, hV, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
        zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
    rw [← mul_assoc]
    exact mul_le_mul hinv hI (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  set S : ℝ := normalizedL2On (cube z n) w with hS
  have hS0 : 0 ≤ S := normalizedL2On_nonneg _ _
  set Λ : ℝ := C * r⁻¹ * r⁻¹ * (Real.sqrt V * S) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hsqrt : Real.sqrt (meanSquareDeviationOn (euclideanBall (toEuc.symm x) r) (u ∘ toEuc) 0) ≤
      Real.sqrt V * S := by
    refine (Real.sqrt_le_sqrt hmsd).trans_eq ?_
    rw [Real.sqrt_mul hV0.le, Real.sqrt_sq hS0]
  -- Taylor's formula on a ball containing the small cube
  set ρ : ℝ := d * ((3 : ℝ) ^ (n - k) / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r / 2 := by
    have h3k : 4 * (d : ℝ) < (3 : ℝ) ^ k := hk₀.trans_le (pow_le_pow_right₀ (by norm_num) hk)
    rw [hρ, hr, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, div_div, mul_div_assoc',
      div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := mul_lt_mul_of_pos_left h3k h3n
    have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ k := by positivity
    linarith only [this, h0]
  have hsubball : Metric.closedBall x ρ ⊆ Metric.ball x (r / 2) :=
    Metric.closedBall_subset_ball hρr
  have hdiff : ∀ p ∈ Metric.closedBall x ρ, DifferentiableAt ℝ u p := fun p hp ↦ by
    have hp' : p ∈ Metric.ball x ((3 : ℝ) ^ n / 2) := by
      refine Metric.ball_subset_ball ?_ (hsubball hp)
      rw [hr]
      linarith only [h3n]
    exact (hharm' p hp').1.differentiableAt (by norm_num)
  have hder : ∀ p ∈ Metric.closedBall x ρ, ‖fderiv ℝ u p - fderiv ℝ u x‖ ≤ Λ * ρ := by
    intro p hp
    have h := H u x (R := (3 : ℝ) ^ n / 2) (r := r) 0 hr0 (by rw [hr]; linarith only [h3n])
      hharm' p (hsubball hp) x (Metric.mem_ball_self (by positivity))
    refine h.trans (mul_le_mul ?_ ?_ (norm_nonneg _) hΛ0)
    · exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    · rwa [Metric.mem_closedBall, dist_eq_norm] at hp
  set φ := fderiv ℝ u x with hφ
  set g : Vec d := fun i ↦ φ (toEuc (basisVec i)) with hg
  have hφg (v : Vec d) : φ (toEuc v) = vecDot g v := by
    have hv : v = ∑ i, v i • (basisVec i : Vec d) := by
      funext j
      simp [basisVec_apply, Finset.sum_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, vecDot, hg, mul_comm]
  refine ⟨w z - vecDot g z, g, fun y hy ↦ ?_⟩
  have hyx : ‖toEuc y - x‖ ≤ ρ := descent_cube_subset_ball hy
  have hyB : toEuc y ∈ Metric.closedBall x ρ := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have htay := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le' hdiff hder
    (Metric.mem_closedBall_self hρ0.le) hyB
  have huy : u (toEuc y) = w y := congrArg w (toEuc.symm_apply_apply y)
  have hux : u x = w z := congrArg w (toEuc.symm_apply_apply z)
  have hlin : φ (toEuc y - x) = vecDot g y - vecDot g z := by
    rw [map_sub, hx, hφg, hφg]
  rw [huy, hux, hlin, Real.norm_eq_abs] at htay
  have heq : w y - affineEval (w z - vecDot g z) g y = w y - w z - (vecDot g y - vecDot g z) := by
    unfold affineEval
    ring
  rw [heq]
  refine htay.trans ((mul_le_mul_of_nonneg_left hyx (mul_nonneg hΛ0 hρ0.le)).trans_eq ?_)
  have hk3 : (3 : ℝ) ^ (n - k) = (3 : ℝ) ^ n * (3 : ℝ) ^ (-(k : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [hΛ, hρ, hr, hk3]
  field_simp
  ring

/-- One step of excess decay through a harmonic function: the factor in front of the excess is
`C 3^{-k}`, and the factor in front of the distance to the harmonic function depends on `k`. -/
theorem exists_descent_excess_step (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ (z : Vec d) (n : ℤ) (k : ℕ), k₀ ≤ k → ∀ F v : Vec d → ℝ,
      HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube z n) →
      MemLp F 2 (volume.restrict (cube z n)) →
      MemLp (fun y ↦ F y - v y) 2 (volume.restrict (cube z n)) →
      affineExcessScaled (n - k) (cube z (n - k)) F ≤
        C * (3 : ℝ) ^ (-(k : ℤ)) * affineExcessScaled n (cube z n) F +
          (C + (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d)) *
            ((3 : ℝ) ^ (-n) * normalizedL2On (cube z n) (fun y ↦ F y - v y)) := by
  obtain ⟨C, hC, k₀, H⟩ := descent_harmonic_taylor d
  refine ⟨C, hC, k₀, fun z n k hk F v hharm hF hFv ↦ ?_⟩
  have h3 : (3 : ℝ) ≠ 0 := three_ne_zero
  set j : ℤ := n - k with hj
  have hjn : j ≤ n := by omega
  have hsub : cube z j ⊆ cube z n := compare_cube_mono z hjn
  set D := normalizedL2On (cube z n) (fun y ↦ F y - v y) with hD
  have hD0 : 0 ≤ D := normalizedL2On_nonneg _ _
  set θ : ℝ := C * (3 : ℝ) ^ (-(k : ℤ)) with hθ
  have hθC : θ ≤ C := mul_le_of_le_one_right hC
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hθ0 : 0 ≤ θ := mul_nonneg hC (zpow_nonneg (by norm_num) _)
  have : IsFiniteMeasure (volume.restrict (cube z n)) :=
    isFiniteMeasure_restrict.2 (isBox_cube z n).isBounded.measure_lt_top.ne
  have haff (c : ℝ) (g : Vec d) : MemLp (affineEval c g) 2 (volume.restrict (cube z n)) := by
    obtain ⟨B, hB⟩ := (isBox_cube z n).isBounded.isCompact_closure.exists_bound_of_continuousOn
      (f := affineEval c g) (Continuous.continuousOn (by unfold affineEval vecDot; fun_prop))
    exact MemLp.of_bound (Continuous.aestronglyMeasurable
      (by unfold affineEval vecDot; fun_prop)) B
      (ae_restrict_of_forall_mem (isBox_cube z n).measurableSet fun y hy ↦ hB y (subset_closure hy))
  have hv : MemLp v 2 (volume.restrict (cube z n)) := by
    have h : MemLp (fun y ↦ F y - (F y - v y)) 2 (volume.restrict (cube z n)) := hF.sub hFv
    simpa only [sub_sub_cancel] using h
  -- the distance on the small cube
  have hdist : normalizedL2On (cube z j) (fun y ↦ F y - v y) ≤
      Real.sqrt (((3 : ℝ) ^ k) ^ d) * D := by
    have hpos (l : ℤ) : 0 < (volume (cube z l)).toReal := (isBox_cube z l).volume_toReal_pos
    refine (normalizedL2On_le_of_subset hsub (hpos n) (hpos j) hFv.integrable_sq).trans_eq ?_
    rw [chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ h3, hj, sub_sub_cancel,
      zpow_natCast]
  have hmain (c : ℝ) (g : Vec d) : affineExcessScaled j (cube z j) F ≤
      θ * ((3 : ℝ) ^ (-n) * affineDistOn (cube z n) F c g) +
        (C + (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d)) * ((3 : ℝ) ^ (-n) * D) := by
    set w : Vec d → ℝ := fun y ↦ v y - affineEval c g y with hw
    have hwL : MemLp w 2 (volume.restrict (cube z n)) := hv.sub (haff c g)
    obtain ⟨c', g', hT⟩ := H z n k hk w (harmonicOnNhd_sub_vec_affine hharm c g) hwL
    set E := C * ((3 : ℝ) ^ (-(k : ℤ))) ^ 2 * normalizedL2On (cube z n) w with hE
    have hE0 : 0 ≤ E := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    have hsum (y : Vec d) : affineEval (c + c') (g + g') y =
        affineEval c g y + affineEval c' g' y := by
      have : vecDot (g + g') y = vecDot g y + vecDot g' y := add_dotProduct _ _ _
      simp only [affineEval, this]
      ring
    have hmem : MemLp (fun y ↦ v y - affineEval (c + c') (g + g') y) 2
        (volume.restrict (cube z j)) :=
      (hv.sub (haff _ _)).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hsup : affineDistOn (cube z j) v (c + c') (g + g') ≤ E := by
      have : IsFiniteMeasure (volume.restrict (cube z j)) :=
        isFiniteMeasure_restrict.2 (isBox_cube z j).isBounded.measure_lt_top.ne
      have hpos := (isBox_cube z j).volume_toReal_pos
      rw [affineDistOn, normalizedL2On]
      refine (Real.sqrt_le_sqrt (y := E ^ 2) ?_).trans_eq (Real.sqrt_sq hE0)
      rw [volumeAverage, inv_mul_le_iff₀ hpos]
      refine (setIntegral_mono_on hmem.integrable_sq (integrableOn_const (C := E ^ 2)
        (isBox_cube z j).isBounded.measure_lt_top.ne) (isBox_cube z j).measurableSet
        fun y hy ↦ ?_).trans_eq ?_
      · refine sq_le_sq' ?_ ?_ <;>
          have h := abs_le.1 (hT y hy) <;>
          simp only [hw, hsum] at h ⊢ <;> linarith only [h.1, h.2]
      · rw [setIntegral_const, smul_eq_mul]
        rfl
    have hraw : affineExcessRaw (cube z j) F ≤ E + Real.sqrt (((3 : ℝ) ^ k) ^ d) * D := by
      refine (csInf_le (affineDistSet_bddBelow _ _) ⟨(c + c', g + g'), rfl⟩).trans ?_
      have heq : (fun y ↦ F y - affineEval (c + c') (g + g') y) = fun y ↦
          (v y - affineEval (c + c') (g + g') y) + (F y - v y) := funext fun y ↦ by ring
      change normalizedL2On (cube z j) (fun y ↦ F y - affineEval (c + c') (g + g') y) ≤ _
      rw [heq]
      exact (normalizedL2On_add_le hmem
        (hFv.mono_measure (Measure.restrict_mono hsub le_rfl))).trans (add_le_add hsup hdist)
    have hwF : normalizedL2On (cube z n) w ≤ affineDistOn (cube z n) F c g + D := by
      have heq : w = fun y ↦ (F y - affineEval c g y) + (-(F y - v y)) :=
        funext fun y ↦ by rw [hw]; ring
      have hneg : normalizedL2On (cube z n) (fun y ↦ -(F y - v y)) = D := by
        simp only [hD, normalizedL2On, neg_sq]
      rw [heq, ← hneg]
      exact normalizedL2On_add_le (hF.sub (haff c g)) hFv.neg
    have h3j : (3 : ℝ) ^ (-j) = (3 : ℝ) ^ k * (3 : ℝ) ^ (-n) := by
      rw [← zpow_natCast, ← zpow_add₀ h3, hj]
      congr 1
      ring
    have hfirst : (3 : ℝ) ^ (-j) * E = θ * ((3 : ℝ) ^ (-n) * normalizedL2On (cube z n) w) := by
      have hkk : (3 : ℝ) ^ k * (3 : ℝ) ^ (-(k : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ h3, add_neg_cancel, zpow_zero]
      rw [h3j, hE, hθ]
      linear_combination
        (C * (3 : ℝ) ^ (-(k : ℤ)) * (3 : ℝ) ^ (-n) * normalizedL2On (cube z n) w) * hkk
    refine (mul_le_mul_of_nonneg_left hraw (zpow_nonneg (by norm_num) _)).trans ?_
    rw [mul_add, hfirst]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwF
      (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-n))) hθ0
    have h2 : (3 : ℝ) ^ (-j) * (Real.sqrt (((3 : ℝ) ^ k) ^ d) * D) =
        (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d) * ((3 : ℝ) ^ (-n) * D) := by
      rw [h3j]
      ring
    have h4 := mul_le_mul_of_nonneg_right hθC
      (mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-n)) hD0)
    rw [h2]
    linarith only [h1, h4]
  have hinf : affineExcessScaled j (cube z j) F -
      (C + (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d)) * ((3 : ℝ) ^ (-n) * D) ≤
      θ * ((3 : ℝ) ^ (-n)) * affineExcessRaw (cube z n) F := by
    rcases hθ0.lt_or_eq with h | h
    · have ht : 0 < θ * (3 : ℝ) ^ (-n) := mul_pos h (zpow_pos three_pos _)
      rw [← div_le_iff₀' ht]
      refine le_csInf (affineDistSet_nonempty _ _) ?_
      rintro _ ⟨⟨c, g⟩, rfl⟩
      rw [div_le_iff₀' ht, mul_assoc, sub_le_iff_le_add]
      exact hmain c g
    · have h' := hmain 0 0
      rw [← h] at h' ⊢
      simp only [zero_mul, zero_add] at h' ⊢
      exact sub_nonpos.2 h'
  rw [mul_assoc] at hinf
  exact sub_le_iff_le_add.1 hinf

end AnomalousScaling.TwoLevel
