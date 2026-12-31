module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Trace.Density
import IntermittentField.Inviscid.Cells.Weak
public import AnomalousScaling.Prelim.Defs.Rotation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Differentiating a translated cell integral

Smooth approximation in the parent cube gives uniform convergence of the
integrated coordinate derivatives over all admissible interior translations.
-/

public section

open MeasureTheory Homogenization Filter Set
open scoped ENNReal Topology

namespace QuenchedIntermittency.FaceAverage

variable {d : ℕ}

private theorem smooth_setIntegral_shift_hasDerivAt {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hbounded : Bornology.IsBounded Q)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ ∫ x in Q, f (x + a • basisVec i))
      (∫ x in Q, fderiv ℝ f (x + t • basisVec i) (basisVec i)) t := by
  let W : Set (ℝ × Vec d) := Metric.closedBall t 1 ×ˢ closure Q
  have hW : IsCompact W := (isCompact_closedBall _ _).prod hbounded.isCompact_closure
  let G (a : ℝ) (x : Vec d) := fderiv ℝ f (x + a • basisVec i) (basisVec i)
  have hc : Continuous (fun p : ℝ × Vec d ↦ G p.1 p.2) :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn hc.continuousOn
  have hcont (a : ℝ) : Continuous (fun x : Vec d ↦ f (x + a • basisVec i)) :=
    hf.continuous.comp (continuous_id.add continuous_const)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 hbounded.measure_lt_top.ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a x ↦ f (x + a • basisVec i)) (F' := G) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t zero_lt_one) (.of_forall fun a ↦ (hcont a).aestronglyMeasurable)
    ((hcont t).continuousOn.integrableOn_compact hbounded.isCompact_closure |>.mono_set subset_closure)
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · exact (ae_restrict_iff' hQ).2 (.of_forall fun x hx a ha ↦
      hC (a, x) ⟨Metric.ball_subset_closedBall ha, subset_closure hx⟩)
  · refine .of_forall fun x a _ ↦ ?_
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • basisVec i) (basisVec i) a := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id a).smul_const (basisVec i)).const_add x
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hline

private theorem tendstoUniformlyOn_setIntegral_shift {U Q : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict U)] {f : ℕ → Vec d → ℝ} {g : Vec d → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h : Tendsto (fun n ↦ eLpNorm (f n - g) 2 (volume.restrict U)) atTop (𝓝 0))
    {S : Set ℝ} {e : Vec d} (hshift : ∀ t ∈ S, translateSet (t • e) Q ⊆ U) :
    TendstoUniformlyOn (fun n t ↦ ∫ x in Q, f n (x + t • e))
      (fun t ↦ ∫ x in Q, g (x + t • e)) atTop S := by
  have hnorm (n : ℕ) : eLpNorm (f n - g) 1 (volume.restrict U) ≤
      eLpNorm (f n - g) 2 (volume.restrict U) *
        (volume.restrict U Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      ((hf n).sub hg).aestronglyMeasurable
  have hfinite : (volume.restrict U Set.univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have htend := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const h (Or.inr hfinite)) (fun _ ↦ zero_le) hnorm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hb : ∀ᶠ n in atTop, eLpNorm (f n - g) 1 (volume.restrict U) < ENNReal.ofReal ε :=
    htend.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [hb] with n hn t ht
  have hf₁ : IntegrableOn (f n) U := (hf n).integrable (by norm_num)
  have hg₁ : IntegrableOn g U := hg.integrable (by norm_num)
  have hfg := hf₁.sub hg₁
  rw [setIntegral_comp_addRight_translateSet, setIntegral_comp_addRight_translateSet, dist_comm,
    dist_eq_norm, ← integral_sub (hf₁.mono_set (hshift t ht)) (hg₁.mono_set (hshift t ht))]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hle := setIntegral_mono_set hfg.norm
    (Eventually.of_forall fun x ↦ norm_nonneg ((f n - g) x)) (hshift t ht).eventuallyLE
  refine hle.trans_lt ?_
  rw [eLpNorm_one_eq_lintegral_enorm hfg.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm hfg,
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  exact hn

/-- The derivative at zero of the integral over a translated interior cell is
the cell integral of the weak coordinate derivative. -/
theorem qigrowD_setIntegral_shift_hasDerivAt {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (SpontaneousStochasticity.openCube z r)) {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hb : Bornology.IsBounded Q) (i : Fin d) {ρ : ℝ} (hρ : 0 < ρ)
    (hshift : ∀ t ∈ Metric.ball (0 : ℝ) ρ,
      translateSet (t • basisVec i) Q ⊆ SpontaneousStochasticity.openCube z r) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Q, u.toFun (x + t • basisVec i))
      (∫ x in Q, u.grad x i) 0 := by
  let U := SpontaneousStochasticity.openCube z r
  have hU := SpontaneousStochasticity.Trace.trace_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨f, hf, hval, hgrad⟩ := SpontaneousStochasticity.Trace.exists_trace_openCube_smooth_approx hr u
  let g (n : ℕ) (x : Vec d) := fderiv ℝ (f n) x (basisVec i)
  have hmem {v : Vec d → ℝ} (hv : Continuous v) : MemLp v 2 (volume.restrict U) :=
    IntermittentField.ivcells_memLp_of_continuous hU.isOpen hU.isBoundedDomain.isBounded hv
  have hG := tendstoUniformlyOn_setIntegral_shift (U := U) (f := g)
    (fun n ↦ hmem (((hf n).continuous_fderiv (by simp)).clm_apply continuous_const))
    (u.gradMemL2 i) (hgrad i) hshift
  have hF := tendstoUniformlyOn_setIntegral_shift (U := U)
    (fun n ↦ hmem (hf n).continuous) u.memL2 hval hshift
  simpa only [zero_smul, add_zero] using
    hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hG
      (.of_forall fun n t _ ↦ smooth_setIntegral_shift_hasDerivAt hQ hb (hf n) i t)
      (fun _ ht ↦ hF.tendsto_at ht) (Metric.mem_ball_self hρ)

end QuenchedIntermittency.FaceAverage
