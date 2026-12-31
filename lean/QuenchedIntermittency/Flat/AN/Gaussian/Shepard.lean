module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Dual functionals on `C(K, V)` as pointwise limits of point evaluations

For a compact metric space `K` and a finite-dimensional normed space `V`, every continuous linear
functional `ℓ` on `C(K, V)` is, at every `f`, a limit of finite combinations `∑_p a_p (f p)` of
point evaluations (`qianG_shepard`).  The approximants are Shepard operators
`f ↦ ∑_p ρ_p(·) f(p)` with weights `ρ_p ∝ (r - dist (·) p)⁺` over a finite `r/2`-net, which
converge to the identity uniformly because `f` is uniformly continuous.  Used to pass from the
point values of a Gaussian field to its continuous linear functionals
(`07-flat.tex:98-100`). -/

public section

open Filter Topology Metric Finset

namespace QuenchedIntermittency

variable {K V : Type*} [MetricSpace K] [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [CompactSpace K] in
/-- A Shepard operator: weights `ρ_p` (a partition of unity subordinate to the `r`-balls around
the points of the net `t`), and `T f = ∑_p ρ_p f(p)`. -/
private theorem qianG_shepard_op (r : ℝ) (hr : 0 < r) (t : Finset K)
    (ht : ∀ x : K, ∃ p ∈ t, dist x p < r / 2) :
    ∃ ρ : K → C(K, ℝ), (∀ p x, 0 ≤ ρ p x) ∧ (∀ x, ∑ p ∈ t, ρ p x = 1) ∧
      (∀ p x, ρ p x ≠ 0 → dist x p < r) := by
  let φ : K → K → ℝ := fun p x ↦ max 0 (r - dist x p)
  have hφc (p : K) : Continuous (φ p) := by fun_prop
  have hΦ (x : K) : r / 2 ≤ ∑ p ∈ t, φ p x := by
    obtain ⟨p, hp, hxp⟩ := ht x
    refine le_trans ?_ (Finset.single_le_sum (f := fun p ↦ φ p x) (fun q _ ↦ le_max_left _ _) hp)
    exact le_trans (by linarith) (le_max_right _ _)
  have hΦpos (x : K) : 0 < ∑ p ∈ t, φ p x := lt_of_lt_of_le (by positivity) (hΦ x)
  refine ⟨fun p ↦ ⟨fun x ↦ φ p x / ∑ q ∈ t, φ q x, ?_⟩, fun p x ↦ ?_, fun x ↦ ?_, fun p x hx ↦ ?_⟩
  · exact (hφc p).div (continuous_finsetSum _ fun q _ ↦ hφc q) fun x ↦ (hΦpos x).ne'
  · exact div_nonneg (le_max_left _ _) (hΦpos x).le
  · simp only [ContinuousMap.coe_mk]
    rw [← Finset.sum_div, div_self (hΦpos x).ne']
  · simp only [ContinuousMap.coe_mk] at hx
    have h0 : φ p x ≠ 0 := fun h ↦ hx (by simp [h])
    rcases le_or_gt r (dist x p) with h | h
    · exact absurd (by simp [φ, max_eq_left (sub_nonpos.2 h)]) h0
    · linarith

/-- Every continuous linear functional on `C(K, V)` is a pointwise limit of finite combinations of
point evaluations `f ↦ a_p (f p)`, `a_p` continuous linear on `V`. -/
theorem qianG_shepard (ℓ : StrongDual ℝ C(K, V)) :
    ∃ s : ℕ → C(K, V) → ℝ, (∀ n, ∃ (t : Finset K) (a : K → StrongDual ℝ V),
        ∀ f, s n f = ∑ p ∈ t, a p (f p)) ∧ ∀ f, Tendsto (fun n ↦ s n f) atTop (𝓝 (ℓ f)) := by
  have hnet (n : ℕ) : ∃ t : Finset K, ∀ x : K, ∃ p ∈ t, dist x p < (1 / ((n : ℝ) + 1)) / 2 := by
    obtain ⟨t, -, htf, htc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := K))
      (show 0 < (1 / ((n : ℝ) + 1)) / 2 by positivity)
    refine ⟨htf.toFinset, fun x ↦ ?_⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (htc (Set.mem_univ x))
    exact ⟨p, by simpa using hp, mem_ball.1 hxp⟩
  choose t ht using hnet
  have hop (n : ℕ) := qianG_shepard_op (1 / ((n : ℝ) + 1)) (by positivity) (t n) (ht n)
  choose ρ hρ0 hρ1 hρr using hop
  -- the operator `T n f = ∑_p ρ_p f(p)`
  let T (n : ℕ) (f : C(K, V)) : C(K, V) :=
    ⟨fun x ↦ ∑ p ∈ t n, ρ n p x • f p, continuous_finsetSum _ fun p _ ↦ (ρ n p).continuous.smul continuous_const⟩
  let A (n : ℕ) (p : K) : V →ₗ[ℝ] C(K, V) :=
    { toFun := fun v ↦ ⟨fun x ↦ ρ n p x • v, (ρ n p).continuous.smul continuous_const⟩
      map_add' := fun v w ↦ by ext x; simp [smul_add]
      map_smul' := fun c v ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.coe_smul, Pi.smul_apply]
        exact smul_comm _ _ _ }
  have hT (n : ℕ) (f : C(K, V)) : T n f = ∑ p ∈ t n, A n p (f p) := by
    ext x; simp [T, A]
  refine ⟨fun n f ↦ ℓ (T n f), fun n ↦ ⟨t n, fun p ↦ ℓ.comp (LinearMap.toContinuousLinearMap (A n p)), fun f ↦ ?_⟩, fun f ↦ ?_⟩
  · show ℓ (T n f) = _
    rw [hT, map_sum]; rfl
  · refine (ℓ.continuous.tendsto f).comp ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have huc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (δ / 2) (by positivity)
    obtain ⟨r, hr, hfr⟩ := huc
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrn : 1 / ((n : ℝ) + 1) < r := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
    have hδ2 : 0 ≤ δ / 2 := by positivity
    refine lt_of_le_of_lt ((ContinuousMap.dist_le hδ2).2 fun x ↦ ?_) (half_lt_self hδ)
    have e : T n f x - f x = ∑ p ∈ t n, ρ n p x • (f p - f x) := by
      simp only [T, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hρ1,
        one_smul]
    rw [dist_eq_norm, e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ t n, ‖ρ n p x • (f p - f x)‖ ≤ ∑ p ∈ t n, ρ n p x * (δ / 2) :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hρ0 n p x)]
            by_cases h0 : ρ n p x = 0
            · simp [h0]
            · refine mul_le_mul_of_nonneg_left ?_ (hρ0 n p x)
              have := hfr (a := p) (b := x) (by rw [dist_comm]; exact lt_trans (hρr n p x h0) hrn)
              rw [← dist_eq_norm]
              exact this.le
      _ = δ / 2 := by rw [← Finset.sum_mul, hρ1, one_mul]

end QuenchedIntermittency
