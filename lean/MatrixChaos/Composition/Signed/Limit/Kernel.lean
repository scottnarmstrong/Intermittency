module

public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.Analysis.Distribution.TestFunction
import MatrixChaos.Composition.Signed.Ibp.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The kernel `G_Φ(z, y) = g(z) · y`, `g = -div Φ` up to sign

`sections/07-pf-composition.tex:17,25`: the pairing of the composition chaos with `Φ` is
`∫ g(φ(y)) · y dy`, with `g` smooth of compact support. Here `G_Φ(z, y) = ∑_j (div Φ_{·j})(z) y_j`
(`g = -div Φ`: the sign is carried by the statement). `G_Φ` vanishes for `|z| > R` and satisfies
`|G_Φ(z, y)| ≤ Λ |y|` and `|G_Φ(z, y) - G_Φ(z', y)| ≤ Λ |z - z'| |y|`.
-/

public section

open Set TopologicalSpace Matrix
open scoped Distributions

namespace MatrixChaos

variable {d : ℕ}

/-- `G_Φ(z, y) = ∑_j (∑_i ∂_i Φ_{ij})(z) y_j`. -/
@[expose] noncomputable def compLimitKernel
    (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (z y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, (jacobian (fun w i => Φ i j w) z).trace * y j

private theorem trace_jacobian_eq (Φ : Fin d → Fin d →
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    (jacobian (fun w i => Φ i j w) z).trace =
      ∑ i, fderiv ℝ (Φ i j) z (EuclideanSpace.single i 1) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact jacobian_apply_of_differentiableAt (Y := fun w i => Φ i j w)
    (differentiableAt_pi.2 fun i => ((Φ i j).contDiff.differentiable (by simp)) z) i i

/-- A directional derivative of a test function is bounded, Lipschitz, and has compact support. -/
private theorem exists_bounds_fderiv_apply
    (f : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ R B C : ℝ, 0 < R ∧ 0 ≤ B ∧ 0 ≤ C ∧ (∀ z, R ≤ ‖z‖ → fderiv ℝ f z v = 0) ∧
      (∀ z, |fderiv ℝ f z v| ≤ B) ∧ ∀ z z', |fderiv ℝ f z v - fderiv ℝ f z' v| ≤ C * ‖z - z'‖ := by
  have hc : HasCompactSupport fun z => fderiv ℝ f z v := f.hasCompactSupport.fderiv_apply ℝ v
  have hd : ContDiff ℝ 1 fun z => fderiv ℝ f z v :=
    (f.contDiff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  obtain ⟨R, hR, hR'⟩ := hc.exists_pos_le_norm
  obtain ⟨B, hB⟩ := hd.continuous.bounded_above_of_compact_support hc
  obtain ⟨C, hC⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨R, max B 0, C, hR, le_max_right _ _, C.2, hR', fun z => ?_, fun z z' => ?_⟩
  · exact (hB z).trans (le_max_left _ _)
  · simpa [Real.dist_eq, dist_eq_norm] using hC.dist_le_mul z z'

/-- `G_Φ(z, y) = ∑_j (∑_i ∂_i Φ_{ij})(z) y_j`, in terms of directional derivatives. -/
theorem compLimitKernel_eq (Φ : Fin d → Fin d →
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (z y : EuclideanSpace ℝ (Fin d)) :
    compLimitKernel Φ z y = ∑ j, ∑ i, fderiv ℝ (Φ i j) z (EuclideanSpace.single i 1) * y j := by
  simp only [compLimitKernel, trace_jacobian_eq, Finset.sum_mul]

/-- `G_Φ` is jointly continuous. -/
theorem continuous_compLimitKernel (Φ : Fin d → Fin d →
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Continuous (Function.uncurry (compLimitKernel Φ)) := by
  have : Function.uncurry (compLimitKernel Φ) = fun p => ∑ j, ∑ i,
      fderiv ℝ (Φ i j) p.1 (EuclideanSpace.single i 1) * p.2 j := funext fun p => compLimitKernel_eq Φ _ _
  rw [this]
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
  exact (((Φ i j).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
    continuous_fst |>.mul ((EuclideanSpace.proj j).continuous.comp continuous_snd)

/-- **Bounds on the kernel.** `G_Φ(z, y) = 0` for `|z| > R`, `|G_Φ(z, y)| ≤ Λ |y|` and
`|G_Φ(z, y) - G_Φ(z', y)| ≤ Λ |z - z'| |y|`. -/
theorem exists_compLimitKernel_bounds (Φ : Fin d → Fin d →
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ∃ R Λ : ℝ, 1 ≤ R ∧ 0 ≤ Λ ∧ (∀ z y, R < ‖z‖ → compLimitKernel Φ z y = 0) ∧
      (∀ z y, |compLimitKernel Φ z y| ≤ Λ * ‖y‖) ∧
      ∀ z z' y, |compLimitKernel Φ z y - compLimitKernel Φ z' y| ≤ Λ * ‖z - z'‖ * ‖y‖ := by
  choose R B C hR hB hC h0 hb hl using fun i j =>
    exists_bounds_fderiv_apply (Φ i j) (EuclideanSpace.single i (1 : ℝ))
  have hRs : ∀ i j, R i j ≤ ∑ i, ∑ j, R i j := fun i j =>
    (Finset.single_le_sum (fun j _ => (hR i j).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, R i j) (fun i _ => Finset.sum_nonneg fun j _ => (hR i j).le)
        (Finset.mem_univ i))
  refine ⟨1 + ∑ i, ∑ j, R i j, ∑ i, ∑ j, (B i j + C i j), ?_, ?_, ?_, ?_, ?_⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hR i j).le]
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (hB i j) (hC i j)
  · intro z y hz
    rw [compLimitKernel_eq]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    rw [h0 i j z (by linarith [hRs i j]), zero_mul]
  · intro z y
    have hy : ∀ j, |y j| ≤ ‖y‖ := fun j => by simpa using PiLp.norm_apply_le y j
    rw [compLimitKernel_eq]
    calc |∑ j, ∑ i, fderiv ℝ (Φ i j) z (EuclideanSpace.single i 1) * y j|
        ≤ ∑ j, ∑ i, (B i j + C i j) * ‖y‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul ((hb i j z).trans (by linarith [hC i j])) (hy j) (abs_nonneg _)
            (by linarith [hB i j, hC i j])
      _ = (∑ i, ∑ j, (B i j + C i j)) * ‖y‖ := by
          simp only [Finset.sum_mul]
          exact Finset.sum_comm
  · intro z z' y
    have hy : ∀ j, |y j| ≤ ‖y‖ := fun j => by simpa using PiLp.norm_apply_le y j
    rw [compLimitKernel_eq, compLimitKernel_eq]
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    calc |∑ j, ∑ i, (fderiv ℝ (Φ i j) z (EuclideanSpace.single i 1) -
          fderiv ℝ (Φ i j) z' (EuclideanSpace.single i 1)) * y j|
        ≤ ∑ j, ∑ i, (B i j + C i j) * ‖z - z'‖ * ‖y‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul ((hl i j z z').trans (mul_le_mul_of_nonneg_right (by linarith [hB i j])
            (norm_nonneg _))) (hy j) (abs_nonneg _) (by positivity [hB i j, hC i j])
      _ = (∑ i, ∑ j, (B i j + C i j)) * ‖z - z'‖ * ‖y‖ := by
          simp only [Finset.sum_mul]
          exact Finset.sum_comm

end MatrixChaos
