module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Extended nonnegative moment norms and countable spatial suprema for the band estimate. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos.Energy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ}

theorem bandsLp_le_iff (hq : 0 < q) (f : Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    eLpNorm' f q P ≤ c ↔ ∫⁻ ω, f ω ^ q ∂P ≤ c ^ q := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  rw [← ENNReal.rpow_le_rpow_iff (z := q) hq, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

theorem bandsLp_mono (hq : 0 ≤ q) {f g : Ω → ℝ≥0∞} (h : f ≤ᵐ[P] g) :
    eLpNorm' f q P ≤ eLpNorm' g q P :=
  ENNReal.rpow_le_rpow
    (lintegral_mono_ae (h.mono fun _ hw => ENNReal.rpow_le_rpow hw hq))
    (one_div_nonneg.mpr hq)

theorem bandsLp_prod {ι : Type*} (hq : 0 < q) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f P) :
    eLpNorm' (∏ i ∈ s, f i) q P = ∏ i ∈ s, eLpNorm' (f i) q P := by
  classical
  have hm : Measurable (fun z : ℝ≥0∞ => z ^ q) := ENNReal.continuous_rpow_const.measurable
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Finset.prod_apply]
  have he (ω : Ω) : (∏ i ∈ s, f i ω) ^ q = ∏ i ∈ s, f i ω ^ q :=
    (ENNReal.prod_rpow_of_nonneg hq.le).symm
  simp_rw [he]
  rw [ENNReal.prod_rpow_of_nonneg (f := fun i => ∫⁻ ω, f i ω ^ q ∂P)
    (one_div_nonneg.mpr hq.le)]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i ω => f i ω ^ q)
    (hi.comp (fun _ z => z ^ q) (fun _ => hm)) (fun i => hm.comp (hf i))]

theorem bands_iSup_dense {S I : Type*} [TopologicalSpace S] {z : I → S}
    (hz : DenseRange z) {f : S → ℝ≥0∞} (hf : Continuous f) :
    (⨆ i, f (z i)) = ⨆ s, f s := by
  apply le_antisymm (iSup_le fun i => le_iSup f (z i))
  exact iSup_le fun s => hz.induction_on s (isClosed_le hf continuous_const)
    (fun i => le_iSup (fun j => f (z j)) i)

theorem bands_iSup_rpow {ι : Type*} (F : ι → ℝ≥0∞) (hq : 0 < q) :
    (⨆ i, F i) ^ q = ⨆ i, F i ^ q := by
  apply le_antisymm
  · rw [← ENNReal.rpow_le_rpow_iff (z := q⁻¹) (inv_pos.mpr hq), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
    refine iSup_le fun i => ?_
    rw [← ENNReal.rpow_le_rpow_iff (z := q) hq, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    exact le_iSup (fun i => F i ^ q) i
  · exact iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup F i) hq.le

theorem bands_frobNorm_continuous {d : ℕ} :
    Continuous (frobNorm (d := d)) := by
  simpa only [Real.rpow_one] using
    (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one)

theorem bands_exists_opNorm_le {d : ℕ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, matrixOpNorm A ≤ B * frobNorm A := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  refine ⟨‖L‖, norm_nonneg L, fun A => ?_⟩
  change ‖L (Matrix.of.symm A)‖ ≤ _
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  exact (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun j => by
      simpa only [Real.norm_eq_abs, Matrix.of_symm_apply] using abs_apply_le_frobNorm A i j

end MatrixChaos.Energy
