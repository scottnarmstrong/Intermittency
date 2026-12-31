module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Fréchet derivatives from coordinate lines

The coordinate path from `x` to `x + v` stays within distance `2 * ‖v‖` of `x`.
The one-dimensional mean-value estimates on its segments control the
Fréchet remainder.
-/

public section

open scoped Topology
open Filter Set

namespace MatrixChaos.Smooth

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Assemble the values of a linear derivative on the coordinate vectors. -/
@[expose] noncomputable def spatialCoordinateDerivative (a : Fin d → F) : EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin d => ℝ) i).smulRight (a i)

theorem spatialCoordinateDerivative_apply (a : Fin d → F) (v : EuclideanSpace ℝ (Fin d)) :
    spatialCoordinateDerivative a v = ∑ i, v i • a i := by
  simp only [spatialCoordinateDerivative, sum_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]

theorem spatialCoordinateDerivative_single (a : Fin d → F) (i : Fin d) :
    spatialCoordinateDerivative a (EuclideanSpace.single i (1 : ℝ)) = a i := by
  classical
  rw [spatialCoordinateDerivative_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem continuous_spatialCoordinateDerivative :
    Continuous (spatialCoordinateDerivative (d := d) (F := F)) := by
  unfold spatialCoordinateDerivative
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) F
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i)).continuous.comp (continuous_apply i)

private noncomputable def coordinateWalk (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if i.val < m then v i else 0

private theorem coordinateWalk_zero (v : EuclideanSpace ℝ (Fin d)) : coordinateWalk v 0 = 0 := by
  ext i
  simp [coordinateWalk]

private theorem coordinateWalk_end (v : EuclideanSpace ℝ (Fin d)) : coordinateWalk v d = v := by
  ext i
  simp [coordinateWalk]

private theorem coordinateWalk_step (v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    coordinateWalk v (m.val + 1) =
      coordinateWalk v m.val + v m • EuclideanSpace.single m (1 : ℝ) := by
  classical
  ext i
  simp only [coordinateWalk, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases h : i = m
  · subst i
    simp
  · have he : ¬ m = i := Ne.symm h
    have hne : i.val ≠ m.val := fun h' => h (Fin.ext h')
    have hlt : i.val < m.val + 1 ↔ i.val < m.val := by omega
    simp [h, hlt]

private theorem norm_coordinateWalk_le (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ‖coordinateWalk v m‖ ≤ ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, coordinateWalk]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (v i)

/-- Continuous coordinate derivatives give the Fréchet derivative in Euclidean space. -/
theorem hasFDerivAt_of_coordinateLines {f : EuclideanSpace ℝ (Fin d) → F} {a : EuclideanSpace ℝ (Fin d) → Fin d → F}
    (ha : ∀ i, Continuous fun x => a x i)
    (hf : ∀ x i r, HasDerivAt (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ)))
      (a (x + r • EuclideanSpace.single i (1 : ℝ)) i) r) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt f (spatialCoordinateDerivative (a x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let c := ε / (d + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : 0 ≤ c := hc.le
  let D := spatialCoordinateDerivative (a x)
  have hD (i) := spatialCoordinateDerivative_single (a x) i
  have hclose : ∀ᶠ z in 𝓝 x, ∀ i, ‖a z i - a x i‖ < c := by
    rw [Filter.eventually_all]
    intro i
    exact (ha i).continuousAt.eventually (Metric.ball_mem_nhds _ hc) |>.mono fun z hz => by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hclose
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (half_pos hδ)] with v hv
  have hv' : ‖v‖ < δ / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  let R (m : ℕ) := f (x + coordinateWalk v m) - f x - D (coordinateWalk v m)
  have hstep (i : Fin d) : ‖R (i.val + 1) - R i.val‖ ≤ c * ‖v‖ := by
    let y := x + coordinateWalk v i.val
    let g (r : ℝ) := f (y + r • EuclideanSpace.single i (1 : ℝ)) - r • a x i
    have hg (r : ℝ) : HasDerivAt g (a (y + r • EuclideanSpace.single i (1 : ℝ)) i - a x i) r :=
      (hf y i r).sub (by simpa using (hasDerivAt_id r).smul_const (a x i))
    have hbound (r : ℝ) (hr : r ∈ uIcc 0 (v i)) :
        ‖a (y + r • EuclideanSpace.single i (1 : ℝ)) i - a x i‖ ≤ c := by
      have hr' : |r| ≤ ‖v‖ :=
        (by simpa using abs_sub_left_of_mem_uIcc hr : |r| ≤ |v i|).trans (PiLp.norm_apply_le v i)
      apply (hball (y := y + r • EuclideanSpace.single i (1 : ℝ)) ?_ i).le
      rw [dist_eq_norm]
      change ‖x + coordinateWalk v i.val + r • EuclideanSpace.single i (1 : ℝ) - x‖ < δ
      rw [add_assoc, add_sub_cancel_left]
      calc
        ‖coordinateWalk v i.val + r • EuclideanSpace.single i (1 : ℝ)‖
            ≤ ‖coordinateWalk v i.val‖ + |r| := by
          simpa [norm_smul, Real.norm_eq_abs] using
            norm_add_le (coordinateWalk v i.val) (r • EuclideanSpace.single i (1 : ℝ))
        _ ≤ ‖v‖ + ‖v‖ := add_le_add (norm_coordinateWalk_le v _) hr'
        _ < δ := by linarith
    have hmv := (convex_uIcc (0 : ℝ) (v i)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hg r).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
    have heq : R (i.val + 1) - R i.val = g (v i) - g 0 := by
      simp only [R, g, y, coordinateWalk_step, add_assoc, map_add, map_smul,
        show D (EuclideanSpace.single i (1 : ℝ)) = a x i from hD i, zero_smul, add_zero, sub_zero]
      abel
    rw [heq]
    exact hmv.trans (by simpa using mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) hc')
  have hR (m : ℕ) (hm : m ≤ d) : ‖R m‖ ≤ m * (c * ‖v‖) := by
    induction m with
    | zero => simp [R, coordinateWalk_zero]
    | succ m ih =>
      have he : R (m + 1) = (R (m + 1) - R m) + R m := (sub_add_cancel _ _).symm
      rw [he, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le _ _).trans ((add_le_add (hstep ⟨m, hm⟩) (ih (Nat.le_of_succ_le hm))).trans_eq
        (add_comm _ _))
  have hend := hR d le_rfl
  simp only [R, coordinateWalk_end] at hend
  exact hend.trans (by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp [c]
    rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith)

end MatrixChaos.Smooth
