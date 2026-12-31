module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.FirstOrder.Shell.Small
import Algsuperdiff.Section4.Support.NormalizedL2
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Adding the fractional seminorms of the fresh forcings

The seminorm in AZ 09:424–430 is an (L²) norm of weighted differences. Its
triangle inequality allows the upper shells to be summed with no loss in
their number.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem freshFrac_triangle_measurable (s : ℝ) (U : Set (Vec d))
    {f g : Vec d → Vec d} (hf : Measurable f) (hg : Measurable g) :
    fracSeminorm s U (f + g) ≤ fracSeminorm s U f + fracSeminorm s U g := by
  let μ := volume.restrict U
  let α : ℝ := -((d : ℝ) + 2 * s)
  let W (p : Vec d × Vec d) : ℝ := vecNorm (p.1 - p.2) ^ (α / 2)
  let F (u : Vec d → Vec d) (p : Vec d × Vec d) : HilbertVec d :=
    W p • HilbertVec.ofVec (u p.1 - u p.2)
  have hnorm (x : Vec d) : ‖HilbertVec.ofVec x‖ = vecNorm x := rfl
  have hW : Measurable W := by
    have hc : Continuous fun p : Vec d × Vec d ↦ vecNorm (p.1 - p.2) := by
      simp only [← hnorm]
      exact ((HilbertVec.ofVecL d).continuous.comp (continuous_fst.sub continuous_snd)).norm
    exact hc.measurable.pow_const _
  have hF {u : Vec d → Vec d} (hu : Measurable u) : Measurable (F u) := by
    exact hW.smul ((HilbertVec.ofVecL d).continuous.measurable.comp
      ((hu.comp measurable_fst).sub (hu.comp measurable_snd)))
  have he (u : Vec d → Vec d) (p : Vec d × Vec d) :
      ‖F u p‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (vecNormSq (u p.1 - u p.2)) * ENNReal.ofReal (vecNorm (p.1 - p.2)) ^ α := by
    by_cases h : p.1 = p.2
    · simp [F, h, vecNormSq, vecDot]
    have hpos : 0 < vecNorm (p.1 - p.2) := by
      rw [← hnorm]
      exact norm_pos_iff.2 (fun hz ↦ h (sub_eq_zero.1 (by
        have hz' : HilbertVec.ofVec (p.1 - p.2) = HilbertVec.ofVec 0 :=
          hz.trans (map_zero (HilbertVec.ofVecL d)).symm
        exact (congrArg HilbertVec.toVec hz').trans rfl)))
    have hnF : ‖F u p‖ = W p * vecNorm (u p.1 - u p.2) := by
      change ‖W p • HilbertVec.ofVec (u p.1 - u p.2)‖ = _
      rw [norm_smul, hnorm, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnF,
      mul_pow, vecNorm_sq_eq_vecNormSq]
    dsimp only [W]
    rw [ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hpos.le _) _), mul_comm,
      ← Real.rpow_two (vecNorm (p.1 - p.2) ^ (α / 2)),
      ← Real.rpow_mul hpos.le, ENNReal.ofReal_rpow_of_pos hpos]
    congr 2
    norm_num
  have hrepr (u : Vec d → Vec d) (hu : Measurable u) :
      fracSeminorm s U u = (volume U)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm (F u) 2 (μ.prod μ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hF hu).aestronglyMeasurable]
    rw [lintegral_prod _ ((hF hu).enorm.pow_const _).aemeasurable]
    simp only [ENNReal.toReal_ofNat, he, fracSeminorm, ENNReal.mul_rpow_of_nonneg _ _
      (by norm_num : (0 : ℝ) ≤ 1 / 2), μ, α]
  rw [hrepr (f + g) (hf.add hg), hrepr f hf, hrepr g hg]
  have hlin : F (f + g) = F f + F g := by
    funext p
    have heq : (f + g) p.1 - (f + g) p.2 = (f p.1 - f p.2) + (g p.1 - g p.2) := by
      simp only [Pi.add_apply]
      abel
    change W p • HilbertVec.ofVecL d ((f + g) p.1 - (f + g) p.2) =
      W p • HilbertVec.ofVecL d (f p.1 - f p.2) + W p • HilbertVec.ofVecL d (g p.1 - g p.2)
    rw [heq, map_add, smul_add]
  rw [hlin, ← mul_add]
  exact mul_le_mul' le_rfl (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Minkowski's inequality for the fractional seminorm of a finite sum. -/
theorem fresh_fracSeminorm_finsetSum_le {ι : Type*} (s : ℝ) (U : Set (Vec d))
    (I : Finset ι) (G : ι → Vec d → Vec d)
    (hG : ∀ i ∈ I, AEMeasurable (G i) (volume.restrict U)) :
    fracSeminorm s U (∑ i ∈ I, G i) ≤ ∑ i ∈ I, fracSeminorm s U (G i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [fracSeminorm, vecNormSq, vecDot]
  | insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hhj := hG j (Finset.mem_insert_self _ _)
    have hhJ : ∀ i ∈ J, AEMeasurable (G i) (volume.restrict U) :=
      fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    have hJ : AEMeasurable (∑ i ∈ J, G i) (volume.restrict U) :=
      Finset.aemeasurable_sum _ hhJ
    have htri := freshFrac_triangle_measurable s U hhj.measurable_mk hJ.measurable_mk
    rw [FirstOrder.foShell_fracSeminorm_congr s
        (hhj.ae_eq_mk.add hJ.ae_eq_mk).symm,
      FirstOrder.foShell_fracSeminorm_congr s hhj.ae_eq_mk.symm,
      FirstOrder.foShell_fracSeminorm_congr s hJ.ae_eq_mk.symm] at htri
    exact htri.trans (add_le_add_right (ih hhJ) _)

end AnomalousScaling.TwoLevel
