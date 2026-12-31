module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # Coordinates of multilinear maps on basis tuples

The `r`-th derivative of a map of `ℝ^d` is described by its values on the basis tuples
`btup a = (e_{a 0}, …, e_{a (r-1)})`. Evaluation at `btup a` and the associated Jacobian coordinate
`jacCoord a` (`v ↦ T (v, btup a)`, a continuous linear map of norm at most `‖T‖`) are the two
operations used to transfer `L^q` limits of jets to the scalar-field setting of the Kolmogorov
continuity theorem (`sections/07-pf-composition.tex:3`).
-/

public section

open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The basis tuple `(e_{a 0}, …, e_{a (r - 1)})`. -/
@[expose] noncomputable def btup {r : ℕ} (a : Fin r → Fin d) : Fin r → EuclideanSpace ℝ (Fin d) :=
  fun i => EuclideanSpace.single (a i) 1

/-- The Jacobian coordinate `v ↦ T (v, btup a)` of an `(r + 1)`-linear map. -/
@[expose] noncomputable def jacCoord {r : ℕ} (a : Fin r → Fin d)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) (btup a)).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) T)

theorem btup_cons {r : ℕ} (j : Fin d) (a : Fin r → Fin d) :
    btup (Fin.cons j a : Fin (r + 1) → Fin d) = Fin.cons (EuclideanSpace.single j 1) (btup a) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [btup]

theorem jacCoord_apply {r : ℕ} (a : Fin r → Fin d)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    jacCoord a T v = T (Fin.cons v (btup a)) := by
  simp [jacCoord, continuousMultilinearCurryLeftEquiv_apply]

theorem jacCoord_sub {r : ℕ} (a : Fin r → Fin d)
    (T T' : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : jacCoord a T - jacCoord a T' = jacCoord a (T - T') := by
  ext v : 1
  simp [jacCoord_apply]

theorem norm_btup_apply_le {r : ℕ} (a : Fin r → Fin d)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : ‖T (btup a)‖ ≤ ‖T‖ := by
  refine (T.le_opNorm _).trans ?_
  simp [btup]

theorem norm_jacCoord_le {r : ℕ} (a : Fin r → Fin d)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : ‖jacCoord a T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [jacCoord_apply]
  refine (T.le_opNorm _).trans ?_
  simp [Fin.prod_univ_succ, btup, mul_comm]

theorem continuous_jacCoord {r : ℕ} (a : Fin r → Fin d) :
    Continuous (jacCoord a : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) → _) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun T T' => by
    rw [dist_eq_norm, dist_eq_norm, jacCoord_sub, NNReal.coe_one, one_mul]
    exact norm_jacCoord_le a (T - T')).continuous

end MatrixChaos
