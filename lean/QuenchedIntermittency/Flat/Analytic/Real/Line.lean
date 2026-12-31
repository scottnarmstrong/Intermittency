module

public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
import Mathlib.Analysis.Analytic.Basic

/-! # Line-analyticity of a real-analytic map

Source: `07:69–71`. Along a line the homogeneous terms of the local series are the monomials
`P_k(s v) = s^k P_k(v)`: the series is a one-variable power series with absolutely summable terms, whose
radius is therefore at least the distance to the boundary of the neighbourhood; no Baire argument is needed. -/

public section

open Filter Topology

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The restriction of a real-analytic map to a line is analytic on all of `ℝ` (Mathlib `AnalyticOnNhd`). -/
theorem qianalytic_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : SkewC2 d → E} (hf : IsRealAnalytic f) (x v : SkewC2 d) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ f (x + t • v)) Set.univ := by
  intro t₀ _
  obtain ⟨U, hU, P, hP⟩ := hf (x + t₀ • v)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have key : ∀ s : ℝ, |s| < δ →
      Summable (fun k ↦ ‖s ^ k • P k (fun _ ↦ v)‖) ∧
        HasSum (fun k ↦ s ^ k • P k (fun _ ↦ v)) (f (x + (t₀ + s) • v)) := by
    intro s hs
    have hmem : x + (t₀ + s) • v ∈ U := by
      apply hεU
      rw [Metric.mem_ball, dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left]
      have hn : ‖s • v‖ = |s| * ‖v‖ := by
        simp only [← Submodule.norm_coe, Submodule.coe_smul, norm_smul, Real.norm_eq_abs]
      refine hn.trans_lt ?_
      have : |s| * ‖v‖ < δ * (‖v‖ + 1) := by nlinarith [norm_nonneg v, abs_nonneg s]
      rwa [show δ * (‖v‖ + 1) = ε from div_mul_cancel₀ _ (by positivity)] at this
    have hsv : x + (t₀ + s) • v - (x + t₀ • v) = s • v := by module
    have := hP _ hmem
    rw [hsv] at this
    simpa [ContinuousMultilinearMap.map_smul_univ] using this
  let q : FormalMultilinearSeries ℝ ℝ E := fun k ↦
    ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (P k (fun _ ↦ v))
  have hq : ∀ k (s : ℝ), q k (fun _ ↦ s) = s ^ k • P k (fun _ ↦ v) := by
    intro k s; simp [q]
  have hrad : ENNReal.ofReal δ ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    refine q.le_radius_of_summable_norm ?_
    have hrδ : (r : ℝ) < δ := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 hr
    refine (key r (by simpa using hrδ)).1.congr fun k ↦ ?_
    simp [q, norm_smul, mul_comm]
  refine ⟨q, ENNReal.ofReal δ, ⟨hrad, by simpa using hδ, fun {y} hy ↦ ?_⟩⟩
  have hy' : |y| < δ := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm] using hy
  simpa [hq] using (key y hy').2

end QuenchedIntermittency
