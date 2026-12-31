module

public import AnomalousScaling.Exports.HarmonicP3
public import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # `H¹₀` is closed under `H¹` limits of `H10Function`s

`ZeroTraceSobolev U` is the closure in `L²(U) × L²(U; ℝ^d)` of the value–gradient graph of
`H10Function U`. Hence an `H¹` function `h` that is an `H¹`-limit of `H10Function`s `v n` (values
and every gradient coordinate converge in `L²(U)`) is an element of `ZeroTraceSobolev U`, with the
same value and gradient. Used by `srh10_mem` (`sections/10-second.tex:89`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling Filter

namespace IntermittentField

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

/-- The Hilbert-vector distance of two weak gradients is at most `d` times the sum of the `L²`
distances of the coordinates. -/
private theorem srh10_edist_grad_le (u v : H1Function U) :
    edist u.gradToHilbertVectorL2 v.gradToHilbertVectorL2 ≤
      ∑ i, (d : ENNReal) * eLpNorm (fun x ↦ u.grad x i - v.grad x i) 2 (volumeMeasureOn U) := by
  rw [Lp.edist_def]
  calc _ = eLpNorm (fun x ↦ HilbertVec.ofVec (u.grad x - v.grad x)) 2 (volumeMeasureOn U) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [u.coeFn_gradToHilbertVectorL2, v.coeFn_gradToHilbertVectorL2] with x hu hv
        simp [hu, hv, hilbertifyVecField]
    _ ≤ eLpNorm (∑ i, fun x ↦ (d : ℝ) * |u.grad x i - v.grad x i|) 2 (volumeMeasureOn U) := by
        refine eLpNorm_mono ?_ fun x ↦ ?_
        · exact (HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable
            ((u.grad_memVectorL2).aestronglyMeasurable.sub (v.grad_memVectorL2).aestronglyMeasurable)
        have h1 : ‖HilbertVec.ofVec (u.grad x - v.grad x)‖ ≤ d * ‖u.grad x - v.grad x‖ :=
          (HilbertVec.ofVecL d).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (HilbertVec.norm_ofVecL_le d) (norm_nonneg _))
        have h2 : ‖u.grad x - v.grad x‖ ≤ ∑ i, |u.grad x i - v.grad x i| := by
          refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).2 fun i ↦ ?_
          simpa using Finset.single_le_sum (f := fun i ↦ |u.grad x i - v.grad x i|)
            (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h3 : 0 ≤ ∑ i, (d : ℝ) * |u.grad x i - v.grad x i| :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        rw [Finset.sum_apply, Real.norm_of_nonneg h3, ← Finset.mul_sum]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d))
    _ ≤ ∑ i, eLpNorm (fun x ↦ (d : ℝ) * |u.grad x i - v.grad x i|) 2 (volumeMeasureOn U) :=
        eLpNorm_sum_le (by norm_num)
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h := eLpNorm_const_smul (μ := volumeMeasureOn U) (p := 2) (d : ℝ)
          (fun x ↦ ‖u.grad x i - v.grad x i‖)
        have h' := eLpNorm_norm (p := 2) (μ := volumeMeasureOn U)
          (fun x ↦ u.grad x i - v.grad x i) ((u.grad_memL2 i).aestronglyMeasurable.sub
            (v.grad_memL2 i).aestronglyMeasurable)
        rw [h'] at h
        simpa [Pi.smul_def, smul_eq_mul] using h


/-- **Closedness of `H¹₀`.** If `h ∈ H¹(U)` is an `H¹`-limit of `H10Function`s `v n` (values and every
gradient coordinate converge in `L²(U)`), then `h` is an element of `H¹₀(U)` (AZ's
`ZeroTraceSobolev U`) with the same value and gradient. -/
theorem srh10_mem_of_approx (h : H1Function U) (v : ℕ → H10Function U)
    (hv : Tendsto (fun n ↦ eLpNorm (fun x ↦ (v n).toFun x - h.toFun x) 2 (volumeMeasureOn U))
      atTop (nhds 0))
    (hg : ∀ i, Tendsto (fun n ↦ eLpNorm (fun x ↦ (v n).grad x i - h.grad x i) 2 (volumeMeasureOn U))
      atTop (nhds 0)) :
    ∃ Z : ZeroTraceSobolev U, ZeroTraceSobolev.toL2 Z = h.toScalarL2 ∧
      ZeroTraceSobolev.gradient Z = h.gradToHilbertVectorL2 := by
  have T1 : Tendsto (fun n ↦ (v n).toH1Function.toScalarL2) atTop (nhds h.toScalarL2) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hv.congr fun n ↦ ?_
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(v n).toH1Function.coeFn_toScalarL2, h.coeFn_toScalarL2] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  have T2 : Tendsto (fun n ↦ (v n).toH1Function.gradToHilbertVectorL2) atTop
      (nhds h.gradToHilbertVectorL2) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hb : Tendsto (fun n ↦ ∑ i, (d : ENNReal) * eLpNorm
        (fun x ↦ (v n).toH1Function.grad x i - h.grad x i) 2 (volumeMeasureOn U)) atTop (nhds 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
        ENNReal.Tendsto.const_mul (hg i) (Or.inr (ENNReal.natCast_ne_top d))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
      fun n ↦ srh10_edist_grad_le _ _
  have hT : Tendsto (fun n ↦ (ZeroTraceSobolev.ofH10Function (v n)).1) atTop
      (nhds ((zeroTraceAmbientEquiv (U := U)).symm (h.toScalarL2, h.gradToHilbertVectorL2))) :=
    ((zeroTraceAmbientEquiv (U := U)).symm.continuous.tendsto _).comp (T1.prodMk_nhds T2)
  have hmem := (zeroTraceClosedSubmodule (U := U)).isClosed.mem_of_tendsto hT
    (Eventually.of_forall fun n ↦ (ZeroTraceSobolev.ofH10Function (v n)).2)
  exact ⟨⟨_, hmem⟩, rfl, rfl⟩

end

end IntermittentField
