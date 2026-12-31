module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Passing uniform test approximations through a sequential limit -/

public section

namespace SpontaneousStochasticity.Current

open Filter
open scoped Topology

/-- An approximating pairing with uniformly vanishing error transfers the
limit of its smooth test values to the original pairing. -/
theorem current_tendsto_of_approximating_pairings {a : ℕ → ℝ} {aSmooth : ℝ → ℕ → ℝ}
    {value error : ℝ → ℝ} {limit : ℝ}
    (hval : Tendsto value (𝓝[>] (0 : ℝ)) (𝓝 limit))
    (herr : Tendsto error (𝓝[>] (0 : ℝ)) (𝓝 0))
    (happrox : ∀ eps > 0, Tendsto (aSmooth eps) atTop (𝓝 (value eps)) ∧
      ∀ᶠ n in atTop, dist (a n) (aSmooth eps n) ≤ error eps) :
    Tendsto a atTop (𝓝 limit) := by
  refine Metric.tendsto_nhds.mpr fun tol htol => ?_
  have hthird : 0 < tol / 3 := by positivity
  have hex : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < eps ∧ dist (value eps) limit < tol / 3 ∧ error eps < tol / 3 :=
    eventually_mem_nhdsWithin.and ((Metric.tendsto_nhds.mp hval (tol / 3) hthird).and
      (herr.eventually (gt_mem_nhds hthird)))
  obtain ⟨eps, heps, hv, he⟩ := hex.exists
  obtain ⟨hconv, hdist⟩ := happrox eps heps
  filter_upwards [hdist, Metric.tendsto_nhds.mp hconv (tol / 3) hthird] with n hn hs
  have h1 := dist_triangle (a n) (aSmooth eps n) limit
  have h2 := dist_triangle (aSmooth eps n) (value eps) limit
  linarith only [h1, h2, hn, hs, hv, he]

/-- The uniform approximation argument produces a limit as well as identifying it. -/
theorem current_exists_limit_of_approximating_pairings {a : ℕ → ℝ} {aSmooth : ℝ → ℕ → ℝ}
    {value error : ℝ → ℝ}
    (herr : Tendsto error (𝓝[>] (0 : ℝ)) (𝓝 0))
    (happrox : ∀ eps > 0, Tendsto (aSmooth eps) atTop (𝓝 (value eps)) ∧
      ∀ᶠ n in atTop, dist (a n) (aSmooth eps n) ≤ error eps) :
    ∃ limit, Tendsto a atTop (𝓝 limit) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun tol htol => ?_
  have hsmall : 0 < tol / 4 := by positivity
  obtain ⟨eps, heps, hb⟩ :=
    (eventually_mem_nhdsWithin.and (herr.eventually (gt_mem_nhds hsmall))).exists
  obtain ⟨hlim, herror⟩ := happrox eps heps
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (herror.and (Metric.tendsto_nhds.mp hlim (tol / 4) hsmall))
  refine ⟨N, fun n hn m hm => ?_⟩
  have ha := dist_triangle (a n) (aSmooth eps n) (a m)
  have hc := dist_triangle (aSmooth eps n) (value eps) (a m)
  have hd := dist_triangle (value eps) (aSmooth eps m) (a m)
  rw [dist_comm (value eps) (aSmooth eps m), dist_comm (aSmooth eps m) (a m)] at hd
  linarith only [ha, hc, hd, (hN n hn).1, (hN n hn).2, (hN m hm).1, (hN m hm).2, hb]

/-- Passing to the limit at fixed smoothing radius preserves the uniform
pairing error. -/
theorem current_bound_approximating_value {a b : ℕ → ℝ} {p q error : ℝ}
    (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q))
    (h : ∀ᶠ n in atTop, dist (a n) (b n) ≤ error) : dist p q ≤ error :=
  le_of_tendsto (ha.dist hb) h

end SpontaneousStochasticity.Current
