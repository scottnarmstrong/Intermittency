module

public import AnomalousScaling.Prelim.Shared.SineH2
import SpontaneousStochasticity.FcNorms.CompactTestMean
import Mathlib.Algebra.Order.Chebyshev
import SpontaneousStochasticity.Perturb.SkewTest

/-!
# `Mᵀ∇p ∈ H¹` for a `C¹` matrix field

The product rule used for the drift term of `sections/12-decay.tex:52-56`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- `Mᵀ∇p ∈ H¹(U)` for a `C¹` matrix field `M` and `p ∈ H²(U)`. -/
theorem lldec2_exists_mul {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {p : H1Function U} (H : HasWeakHessianOn U p) {M : Vec d → Mat d}
    (hM : ∀ i j, ContDiff ℝ 1 fun y ↦ M y i j) (i : Fin d) :
    ∃ Φ : H1Function U, (∀ y, Φ.toFun y = ∑ j, M y j i * p.grad y j) ∧
      ∀ y l, Φ.grad y l =
        ∑ j, (fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j + M y j i * H.hess j l y) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  set m : Fin d → H1Function U := fun j ↦
    H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (hM j i) with hm
  have hbdd {f : Vec d → ℝ} (hf : Continuous f) :
      MemLp f ∞ (volume.restrict U) := by
    obtain ⟨R, -, hR⟩ := hU.isBoundedDomain.isBounded.subset_ball_lt 0 (0 : Vec d)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
      hf.continuousOn
    exact memLp_top_of_bound hf.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hU.isOpen.measurableSet fun x hx ↦
        hC x (Metric.ball_subset_closedBall (hR hx)))
  have hMb (j : Fin d) : MemLp (fun y ↦ M y j i) ∞ (volume.restrict U) := hbdd (hM j i).continuous
  have hDb (j l : Fin d) : MemLp (fun y ↦ fderiv ℝ (fun z ↦ M z j i) y (basisVec l)) ∞
      (volume.restrict U) :=
    hbdd (((hM j i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hv (j : Fin d) : MemLp (fun y ↦ M y j i * p.grad y j) 2 (volume.restrict U) :=
    (hMb j).mul (p.grad_memL2 j) (r := 2)
  have hg1 (j l : Fin d) : MemLp (fun y ↦
      fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j) 2 (volume.restrict U) :=
    (hDb j l).mul (p.grad_memL2 j) (r := 2)
  have hg2 (j l : Fin d) : MemLp (fun y ↦ M y j i * H.hess j l y) 2 (volume.restrict U) :=
    (hMb j).mul (H.hess_memL2 j l) (r := 2)
  refine ⟨{
    toFun := fun y ↦ ∑ j, M y j i * p.grad y j
    grad := fun y l ↦ ∑ j,
      (fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j + M y j i * H.hess j l y)
    memL2 := memLp_finsetSum _ fun j _ ↦ hv j
    gradMemL2 := fun l ↦ memLp_finsetSum _ fun j _ ↦ (hg1 j l).add (hg2 j l)
    hasWeakGradient := fun l ψ hψ hc hs ↦ ?_ }, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hψ2 : MemLp ψ ∞ (volume.restrict U) := hbdd hψ.continuous
  have hdψ : MemLp (fun y ↦ fderiv ℝ ψ y (basisVec l)) ∞ (volume.restrict U) :=
    hbdd ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have key (j : Fin d) :
      ∫ y in U, M y j i * p.grad y j * fderiv ℝ ψ y (basisVec l) =
        -∫ y in U, (fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j +
          M y j i * H.hess j l y) * ψ y := by
    have h := SpontaneousStochasticity.Perturb.perturb_integral_mul_partial hU.isOpen
      hU.isBoundedDomain.isBounded (m j) (H.gradCoordH1Function j) l hψ hc hs
    change ∫ y in U, p.grad y j * fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * ψ y =
      -∫ y in U, M y j i * (ψ y * H.hess j l y + p.grad y j * fderiv ℝ ψ y (basisVec l)) at h
    have i1 : Integrable (fun y ↦ M y j i * p.grad y j * fderiv ℝ ψ y (basisVec l))
        (volume.restrict U) := ((hv j).mul hdψ (r := 2)).integrable one_le_two |>.congr
      (ae_of_all _ fun y ↦ by simp only [Pi.mul_apply])
    have i2 : Integrable (fun y ↦ M y j i * H.hess j l y * ψ y) (volume.restrict U) :=
      ((hψ2.mul (hg2 j l) (r := 2)).integrable one_le_two).congr
        (ae_of_all _ fun y ↦ by simp only [Pi.mul_apply]; ring)
    have i3 : Integrable (fun y ↦
        fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j * ψ y) (volume.restrict U) :=
      ((hψ2.mul (hg1 j l) (r := 2)).integrable one_le_two).congr
        (ae_of_all _ fun y ↦ by simp only [Pi.mul_apply]; ring)
    have e1 : ∫ y in U, M y j i * (ψ y * H.hess j l y + p.grad y j * fderiv ℝ ψ y (basisVec l)) =
        (∫ y in U, M y j i * H.hess j l y * ψ y) +
          ∫ y in U, M y j i * p.grad y j * fderiv ℝ ψ y (basisVec l) := by
      rw [← integral_add i2 i1]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have e2 : ∫ y in U, p.grad y j * fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * ψ y =
        ∫ y in U, fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j * ψ y :=
      integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have e3 : ∫ y in U, (fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j +
          M y j i * H.hess j l y) * ψ y =
        (∫ y in U, fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j * ψ y) +
          ∫ y in U, M y j i * H.hess j l y * ψ y := by
      rw [← integral_add i3 i2]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [e1, e2] at h
    rw [e3]
    linarith
  have iL (j : Fin d) : Integrable (fun y ↦
      M y j i * p.grad y j * fderiv ℝ ψ y (basisVec l)) (volume.restrict U) :=
    ((hv j).mul hdψ (r := 2)).integrable one_le_two |>.congr
      (ae_of_all _ fun y ↦ by simp only [Pi.mul_apply])
  have iR (j : Fin d) : Integrable (fun y ↦
      (fderiv ℝ (fun z ↦ M z j i) y (basisVec l) * p.grad y j + M y j i * H.hess j l y) * ψ y)
      (volume.restrict U) :=
    ((hψ2.mul ((hg1 j l).add (hg2 j l)) (r := 2)).integrable one_le_two).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.mul_apply, Pi.add_apply]; ring)
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ iL j, integral_finsetSum _ fun j _ ↦ iR j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ key j

/-- The sizes of `Mᵀ∇p` and of its gradient, pointwise. -/
theorem lldec2_mul_sq_le (v : Fin d → ℝ) (H : Fin d → Fin d → ℝ) (m : Fin d → Fin d → ℝ)
    (n : Fin d → Fin d → Fin d → ℝ) {B c : ℝ} (hm : ∀ j i, |m j i| ≤ B)
    (hn : ∀ j i l, |n j i l| ≤ c * B) :
    (∑ i, (∑ j, m j i * v j) ^ 2 ≤ (d : ℝ) ^ 2 * B ^ 2 * ∑ j, v j ^ 2) ∧
      ∑ i, ∑ l, (∑ j, (n j i l * v j + m j i * H j l)) ^ 2 ≤
        2 * (d : ℝ) ^ 3 * B ^ 2 * (c ^ 2 * (∑ j, v j ^ 2) + ∑ j, ∑ l, H j l ^ 2) := by
  have hcs (f : Fin d → ℝ) : (∑ j, f j) ^ 2 ≤ d * ∑ j, f j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using h
  have hsq {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 :=
    sq_le_sq.2 (h.trans (le_abs_self b))
  have hV : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · have h (i : Fin d) : (∑ j, m j i * v j) ^ 2 ≤ d * (B ^ 2 * ∑ j, v j ^ 2) := by
      refine (hcs _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hsq (hm j i)) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have h (i l : Fin d) : (∑ j, (n j i l * v j + m j i * H j l)) ^ 2 ≤
        2 * d * B ^ 2 * (c ^ 2 * (∑ j, v j ^ 2) + ∑ j, H j l ^ 2) := by
      refine (hcs _).trans ?_
      have h1 (j : Fin d) : (n j i l * v j + m j i * H j l) ^ 2 ≤
          2 * B ^ 2 * (c ^ 2 * v j ^ 2 + H j l ^ 2) := by
        refine (add_sq_le).trans ?_
        have h2 := mul_le_mul_of_nonneg_right (hsq (hn j i l)) (sq_nonneg (v j))
        have h3 := mul_le_mul_of_nonneg_right (hsq (hm j i)) (sq_nonneg (H j l))
        rw [mul_pow, mul_pow]
        nlinarith only [h2, h3]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h1 j)
        (Nat.cast_nonneg _)).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ h i l).trans ?_
    have e : ∑ i : Fin d, ∑ l : Fin d,
        2 * d * B ^ 2 * (c ^ 2 * (∑ j, v j ^ 2) + ∑ j, H j l ^ 2) =
        2 * (d : ℝ) ^ 2 * B ^ 2 *
          (d * (c ^ 2 * ∑ j, v j ^ 2) + ∑ j, ∑ l, H j l ^ 2) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_comm (f := fun l j ↦ H j l ^ 2)]
      ring
    rw [e]
    have hH : 0 ≤ ∑ j, ∑ l, H j l ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcV : 0 ≤ c ^ 2 * ∑ j, v j ^ 2 := mul_nonneg (sq_nonneg _) hV
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : (d : ℝ) * (c ^ 2 * ∑ j, v j ^ 2) + ∑ j, ∑ l, H j l ^ 2 ≤
        d * (c ^ 2 * (∑ j, v j ^ 2) + ∑ j, ∑ l, H j l ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hd1 hH]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

end LagrangianIntermittency.Decay
