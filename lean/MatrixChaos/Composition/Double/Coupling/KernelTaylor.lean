module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Instance.Kernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Support

/-! # A quadratic bound for the second derivatives of the covariance

For the covariance `Q` of Assumption 3.1, every second derivative `∂_e ∂_e Q_{ik}` is smooth, even and
compactly supported, hence `|∂_e ∂_e Q_{ik}(w) - ∂_e ∂_e Q_{ik}(0)| ≤ L |w|²`
(`sections/07-pf-composition.tex:58`, `E|Dψ(w) - Dψ(0)|_F² ≤ C_Q (1 ∧ |w|²)`).
-/

public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem couple_hasFDerivAt_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E d → G} (hf : Differentiable ℝ f) (z : E d) :
    HasFDerivAt (fun w => f (-w)) ((fderiv ℝ f (-z)).comp (-ContinuousLinearMap.id ℝ _)) z :=
  (hf (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg

/-- The derivative of an even differentiable function is odd. -/
private theorem couple_fderiv_odd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E d → G} (hf : Differentiable ℝ f) (he : ∀ z, f (-z) = f z) (z : E d) :
    fderiv ℝ f (-z) = -fderiv ℝ f z := by
  have h := (couple_hasFDerivAt_neg hf z).fderiv
  have h2 : (fun w => f (-w)) = f := funext he
  rw [h2] at h
  ext v
  have := congrArg (fun L : E d →L[ℝ] G => L v) h
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at this
  simp only [neg_apply]
  rw [this, neg_neg]

/-- The derivative of an odd differentiable function is even. -/
private theorem couple_fderiv_even {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E d → G} (hf : Differentiable ℝ f) (ho : ∀ z, f (-z) = -f z) (z : E d) :
    fderiv ℝ f (-z) = fderiv ℝ f z := by
  have h := (couple_hasFDerivAt_neg hf z).fderiv
  have h2 : (fun w => f (-w)) = fun w => -f w := funext ho
  rw [h2, fderiv_fun_neg] at h
  ext v
  have := congrArg (fun L : E d →L[ℝ] G => L v) h
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, neg_inj] at this
  exact this.symm

/-- A smooth, even, compactly supported function `R` has `|R w - R 0| ≤ L |w|²`. -/
private theorem couple_even_quadratic {R : E d → ℝ} (hR : ContDiff ℝ (⊤ : ℕ∞) R)
    (hs : HasCompactSupport R) (he : ∀ z, R (-z) = R z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : E d, |R w - R 0| ≤ L * ‖w‖ ^ 2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ R) := hR.fderiv_right (m := 1) (by norm_num)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ)) hD one_ne_zero
  have h0 : fderiv ℝ R 0 = 0 := by
    have := couple_fderiv_odd (hR.differentiable (by norm_num)) he 0
    rw [neg_zero] at this
    ext v
    have := congrArg (fun L : E d →L[ℝ] ℝ => L v) this
    simp only [neg_apply] at this
    simp only [zero_apply]
    linarith
  have h1 : ∀ z, ‖fderiv ℝ R z‖ ≤ L * ‖z‖ := fun z => by
    simpa [h0, dist_eq_norm] using hL.dist_le_mul z 0
  refine ⟨L, L.coe_nonneg, fun w => ?_⟩
  have h2 := (convex_closedBall (0 : E d) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
    (f := R) (C := L * ‖w‖) (fun y _ => hR.differentiable (by norm_num) y)
    (fun y hy => (h1 y).trans (mul_le_mul_of_nonneg_left (by simpa using hy) L.coe_nonneg))
    (Metric.mem_closedBall_self (norm_nonneg w)) (y := w) (by simp)
  rw [← Real.norm_eq_abs]
  simpa [sq, mul_assoc] using h2

/-- The second directional derivative of a smooth, even, compactly supported function is within
`L |w|²` of its value at the origin. -/
private theorem couple_second_deriv_quadratic {Φ : E d → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hs : HasCompactSupport Φ) (he : ∀ z, Φ (-z) = Φ z) (e : E d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : E d, |fderiv ℝ (fun z => fderiv ℝ Φ z e) w e -
      fderiv ℝ (fun z => fderiv ℝ Φ z e) 0 e| ≤ L * ‖w‖ ^ 2 := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ Φ z e) :=
    (hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψd : Differentiable ℝ (fun z => fderiv ℝ Φ z e) := hψ.differentiable (by norm_num)
  have hodd : ∀ z, fderiv ℝ Φ (-z) e = -fderiv ℝ Φ z e := fun z => by
    rw [couple_fderiv_odd (hΦ.differentiable (by norm_num)) he z]
    rfl
  have hsψ : HasCompactSupport (fun z => fderiv ℝ Φ z e) :=
    (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E d →L[ℝ] ℝ => L e) (by simp)
  refine couple_even_quadratic
    (R := fun w => fderiv ℝ (fun z => fderiv ℝ Φ z e) w e)
    ((hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
    ((hsψ.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E d →L[ℝ] ℝ => L e) (by simp)) fun w => ?_
  simp only [couple_fderiv_even hψd hodd w]

/-- The second derivatives of the covariance along coordinate directions are within `L |w|²` of
their value at the origin. -/
theorem IsIsotropicDivFreeCov.exists_second_deriv_quadratic (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i k a : Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z (EuclideanSpace.single a 1)) w
          (EuclideanSpace.single a 1) -
        fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z (EuclideanSpace.single a 1)) 0
          (EuclideanSpace.single a 1)| ≤ L * ‖w‖ ^ 2 := by
  have h (i k a : Fin d) := couple_second_deriv_quadratic
    (Φ := fun z => Q z i k) (contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k)
    (hQ.hasCompactSupport.comp_left (g := fun M : Matrix (Fin d) (Fin d) ℝ => M i k) rfl)
    (fun z => by simp only [hQ.even hd z]) (EuclideanSpace.single a 1)
  choose L hL0 hL using h
  refine ⟨∑ i, ∑ k, ∑ a, L i k a, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun a _ => hL0 i k a, fun i k a w => (hL i k a w).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (Finset.single_le_sum (f := fun a => L i k a) (fun a _ => hL0 i k a) (Finset.mem_univ a)).trans
    ((Finset.single_le_sum (f := fun k => ∑ a, L i k a) (fun k _ => Finset.sum_nonneg fun a _ => hL0 i k a)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, ∑ a, L i k a)
        (fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => hL0 i k a) (Finset.mem_univ i)))

/-- The second derivatives of the covariance are continuous. -/
theorem IsIsotropicDivFreeCov.continuous_second_deriv (hQ : IsIsotropicDivFreeCov Q)
    (i k : Fin d) (e : EuclideanSpace ℝ (Fin d)) :
    Continuous fun w => fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i k) z e) w e := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z i k) :=
    contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ (fun z' => Q z' i k) z e) :=
    (hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact ((hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous

end MatrixChaos
