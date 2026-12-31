module

public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
import Mathlib.Analysis.Analytic.OfScalars

/-! # From Mathlib analyticity to `IsRealAnalytic`

Source: `sections/01-statements.tex:167–175` (d.AN), `07:69–71`. `IsRealAnalytic` is the literal local series
with absolutely convergent terms; a Mathlib `AnalyticOnNhd` map has such a series on the ball of convergence. -/

public section

open Filter Topology

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A map from `𝓑 = SkewC2 d` which is Mathlib-analytic on the whole space is `IsRealAnalytic`. -/
theorem qianalytic_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : SkewC2 d → E} (hf : AnalyticOnNhd ℝ f Set.univ) : IsRealAnalytic f := by
  intro b₀
  obtain ⟨P, r, hP⟩ := hf b₀ (Set.mem_univ _)
  refine ⟨Metric.eball b₀ r, Metric.eball_mem_nhds _ hP.r_pos, P, fun b hb => ?_⟩
  have hy : b - b₀ ∈ Metric.eball (0 : SkewC2 d) r := by
    simpa [edist_eq_enorm_sub, Metric.mem_eball] using hb
  refine ⟨P.summable_norm_apply (by rw [Metric.mem_eball] at hy ⊢; exact hy.trans_le hP.r_le), ?_⟩
  simpa using hP.hasSum hy

end QuenchedIntermittency
