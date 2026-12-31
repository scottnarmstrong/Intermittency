module

public import MatrixChaos.Spectra.Flow
import Mathlib.Topology.Instances.Matrix

/-! # Continuity of the QR factors along a path of invertible matrices (Lemma 9.2)

Source: `sections/09-thin.tex:24-34`. Gram–Schmidt is continuous on linearly independent families;
hence `U` and `R = Uᵗ X` are continuous in time. The log-diagonal is
`MatrixChaos.continuous_qrLog_of_det_ne_zero`. -/

public section

open Matrix MatrixChaos InnerProductSpace

namespace ScalarMultifractal.QR.Pointwise

variable {d : ℕ} {T : Type*} [TopologicalSpace T]

/-- The Gram–Schmidt vectors of a continuous path of linearly independent families are
continuous. -/
theorem continuous_gramSchmidt {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι] {f : T → ι → E}
    (hf : ∀ i, Continuous fun t => f t i) (hli : ∀ t, LinearIndependent ℝ (f t)) (i : ι) :
    Continuous fun t => gramSchmidt ℝ (f t) i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine (continuous_congr fun t => gramSchmidt_def ℝ (f t) i).2 ?_
    simp only [Submodule.starProjection_singleton]
    refine (hf i).sub (continuous_finsetSum _ fun j hj => ?_)
    have hj := ih j (Finset.mem_Iio.1 hj)
    exact ((hj.inner (hf i)).div₀ (RCLike.continuous_ofReal.comp (hj.norm.pow 2)) fun t => by
      simpa using gramSchmidt_ne_zero j (hli t)).smul hj

/-- The orthogonal factor is continuous along a continuous path of invertible matrices. -/
theorem continuous_qrFrame {X : T → Matrix (Fin d) (Fin d) ℝ} (hc : Continuous X)
    (hX : ∀ t, (X t).det ≠ 0) : Continuous fun t => qrFrame (X t) (hX t) := by
  have hli (t : T) :
      LinearIndependent ℝ (WithLp.toLp 2 ∘ (X t).col : _ → EuclideanSpace ℝ (Fin d)) :=
    (linearIndependent_cols_of_det_ne_zero (hX t)).map' (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap
      (LinearEquiv.ker _)
  have hcol (j : Fin d) :
      Continuous fun t => (WithLp.toLp 2 ((X t).col j) : EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hc.matrix_elem i j)
  refine continuous_matrix fun i j => ?_
  have hg := continuous_gramSchmidt hcol hli j
  exact (PiLp.continuous_apply 2 _ i).comp
    ((hg.norm.inv₀ fun t => norm_ne_zero_iff.2 (gramSchmidt_ne_zero j (hli t))).smul hg)

/-- The triangular factor is continuous along a continuous path of invertible matrices. -/
theorem continuous_qrFactor {X : T → Matrix (Fin d) (Fin d) ℝ} (hc : Continuous X)
    (hX : ∀ t, (X t).det ≠ 0) : Continuous fun t => (qrFrame (X t) (hX t))ᵀ * X t :=
  (continuous_qrFrame hc hX).matrix_transpose.matrix_mul hc

end ScalarMultifractal.QR.Pointwise
