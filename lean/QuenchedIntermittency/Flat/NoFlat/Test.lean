module

public import QuenchedIntermittency.Flat.NoFlat.Gram
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
import QuenchedIntermittency.Flat.NoFlat.Analytic
import QuenchedIntermittency.Flat.Gram.Close

/-! # The real-analytic Gram test on a top-shell fibre -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The determinant of the centred Gram matrix of an analytic response,
evaluated after translation by the top shells of the seed sample. -/
theorem qinoflat_gram_test_analytic (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)]
    {Φ : SkewC2 d → Fin d → qiLittleHolder d} (hΦ : IsRealAnalytic Φ) (s : SkewC2 d) :
    IsRealAnalytic (fun b ↦ qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (b - s) i))) := by
  let T : (Fin d → qiLittleHolder d) →L[ℝ] (Fin d → Lp ℝ 2 (volume.restrict Q)) :=
    ContinuousLinearMap.pi fun i ↦ (qinoflat_profile Q).comp (ContinuousLinearMap.proj i)
  have hg : AnalyticOnNhd ℝ (qinoflat_det Q ∘ T) univ :=
    fun v _ ↦ (qinoflat_det_analytic Q (T v) (mem_univ _)).comp (T.analyticAt v)
  have h := qinoflat_isRealAnalytic_comp hΦ hg
  intro b₀
  obtain ⟨U, hU, P, hP⟩ := h (b₀ - s)
  have hc : Continuous (fun b : SkewC2 d ↦ b - s) := continuous_id.sub continuous_const
  refine ⟨(fun b : SkewC2 d ↦ b - s) ⁻¹' U, hc.continuousAt.preimage_mem_nhds hU, P, ?_⟩
  intro b hb
  have he : b - s - (b₀ - s) = b - b₀ := by abel
  have H := hP (b - s) hb
  rw [he] at H
  exact H

/-- An (L^2) perturbation of the coordinate functions within the threshold
of Lemma 9.1(c) gives a nonzero Gram test at complete shell removal. -/
theorem qinoflat_gram_test_ne_zero
    (c : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    [IsFiniteMeasure (volume.restrict (Metric.ball c (ℓ / 2)))]
    (v : Fin d → qiLittleHolder d)
    (hv : ∑ i, eLpNorm (fun x ↦ v i (qiflatS1_clamp x) - x i) 2
      (volume.restrict (Metric.ball c (ℓ / 2))) ≤
        ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2))) :
    qinoflat_det (Metric.ball c (ℓ / 2)) (fun i ↦ qinoflat_profile _ (v i)) ≠ 0 := by
  rw [qinoflat_det_eq _ _ _ (fun i ↦ qinoflat_profile_ae _ (v i))]
  exact ((show (0 : ℝ) < (ℓ ^ 2 / 48) ^ d by positivity).trans_le
    (qigram_det_ge c hℓ hv)).ne'

end QuenchedIntermittency.Flat
