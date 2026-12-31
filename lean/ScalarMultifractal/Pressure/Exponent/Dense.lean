module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Convex.Continuous

/-!
# Convex functions which converge at a dense set of orders

Let `F i` be convex on `(a, b)`, eventually along a filter. An upper bound `F i ≤ g + ε` at a dense set of points holds
locally uniformly on `(a, b)`; the lower bound `g - ε ≤ F i` too, if moreover the `F i` are bounded above at each point
of the dense set (without this the lower bound can fail at the other points: `F n x = n |x - p| - 1`). Hence
convergence at a dense set implies locally uniform convergence to a convex function: Step 3 of the proof of
Theorem 3.6(b) of *The multifractal structure* (`sections/06-pressure.tex:168`).
-/

public section

open Filter Topology Set

namespace ScalarMultifractal.Pressure.Exponent

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {g : ℝ → ℝ} {D K : Set ℝ} {a b : ℝ}

/-- A pointwise limit of convex functions is convex. -/
theorem convexOn_of_tendsto [l.NeBot] {s : Set ℝ} (hF : ∀ᶠ i in l, ConvexOn ℝ s (F i))
    (h : ∀ x ∈ s, Tendsto (F · x) l (𝓝 (g x))) : ConvexOn ℝ s g := by
  have hs : Convex ℝ s := hF.exists.choose_spec.1
  exact ⟨hs, fun x hx y hy u v hu hv huv ↦ le_of_tendsto_of_tendsto (h _ (hs hx hy hu hv huv))
    (((h x hx).const_smul u).add ((h y hy).const_smul v)) (hF.mono fun i hi ↦ hi.2 hx hy hu hv huv)⟩

/-- A property which holds eventually near each point of a compact set holds eventually on the set. -/
private theorem eventually_forall_mem_of_local {P : ι → ℝ → Prop} (hK : IsCompact K)
    (h : ∀ p ∈ K, ∃ V ∈ 𝓝 p, ∀ᶠ i in l, ∀ x ∈ V, P i x) : ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  refine hK.induction_on (p := fun s ↦ ∀ᶠ i in l, ∀ x ∈ s, P i x) (by simp)
    (fun s t hst ht ↦ ht.mono fun i hi x hx ↦ hi x (hst hx))
    (fun s t hs ht ↦ (hs.and ht).mono fun i hi x hx ↦ hx.elim (hi.1 x) (hi.2 x)) fun p hp ↦ ?_
  obtain ⟨V, hV, hPV⟩ := h p hp
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hPV⟩

/-- Points of a dense set on both sides of `p`, inside a neighbourhood of `p`. -/
private theorem exists_dense_btwn (hD : Dense D) {p : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 p) :
    ∃ s ∈ D, ∃ t ∈ D, s < p ∧ p < t ∧ Icc s t ⊆ U := by
  obtain ⟨u, v, hp, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  obtain ⟨s, hsD, hs⟩ := hD.exists_between hp.1
  obtain ⟨t, htD, ht⟩ := hD.exists_between hp.2
  exact ⟨s, hsD, t, htD, hs.2, ht.1, fun x hx ↦ huv ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩⟩

/-- **The upper bound.** Convex functions with `limsup F i ≤ g` at a dense set of points of `(a, b)`, `g` continuous,
satisfy `F i ≤ g + ε` eventually, uniformly on each compact subset of `(a, b)`. -/
theorem eventually_le_of_dense (hD : Dense D) (hF : ∀ᶠ i in l, ConvexOn ℝ (Ioo a b) (F i))
    (hg : ContinuousOn g (Ioo a b))
    (h : ∀ q ∈ D ∩ Ioo a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, F i q ≤ g q + ε)
    (hK : IsCompact K) (hKab : K ⊆ Ioo a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, F i x ≤ g x + ε := by
  refine eventually_forall_mem_of_local hK fun p hp ↦ ?_
  have hab : Ioo a b ∈ 𝓝 p := isOpen_Ioo.mem_nhds (hKab hp)
  have hgp := Metric.continuousAt_iff'.1 (hg.continuousAt hab) (ε / 3) (by positivity)
  obtain ⟨s, hs, t, ht, hsp, hpt, hst⟩ := exists_dense_btwn hD (inter_mem hab hgp)
  have hd (x) (hx : x ∈ Icc s t) := abs_lt.1 (Real.dist_eq _ _ ▸ (hst hx).2 : |g x - g p| < ε / 3)
  have hsI : s ∈ Icc s t := ⟨le_rfl, (hsp.trans hpt).le⟩
  have htI : t ∈ Icc s t := ⟨(hsp.trans hpt).le, le_rfl⟩
  refine ⟨Icc s t, Icc_mem_nhds hsp hpt, ?_⟩
  filter_upwards [hF, h s ⟨hs, (hst hsI).1⟩ (ε / 3) (by positivity),
    h t ⟨ht, (hst htI).1⟩ (ε / 3) (by positivity)] with i hi h1 h2 x hx
  have hm := hi.le_max_of_mem_Icc (hst hsI).1 (hst htI).1 hx
  have : max (F i s) (F i t) ≤ g p + 2 * (ε / 3) :=
    max_le (by linarith [(hd s hsI).2]) (by linarith [(hd t htI).2])
  linarith [(hd x hx).1]

/-- Convex functions which are bounded above at each point of a dense set, and below at some point near `p`, are
Lipschitz near `p` with one constant. -/
private theorem exists_lipschitzOnWith_nhds (hD : Dense D) (hF : ∀ᶠ i in l, ConvexOn ℝ (Ioo a b) (F i))
    (hup : ∀ q ∈ D ∩ Ioo a b, ∃ M : ℝ, ∀ᶠ i in l, F i q ≤ M)
    (hlow : ∀ q ∈ D ∩ Ioo a b, ∃ m : ℝ, ∀ᶠ i in l, m ≤ F i q) {p : ℝ} (hp : p ∈ Ioo a b) :
    ∃ L : NNReal, ∃ V ∈ 𝓝 p, V ⊆ Ioo a b ∧ ∀ᶠ i in l, LipschitzOnWith L (F i) V := by
  obtain ⟨s, hs, t, ht, hsp, hpt, hst⟩ := exists_dense_btwn hD (isOpen_Ioo.mem_nhds hp)
  -- a ball around a point `r` of `D`, whose half contains `p`
  set ρ := min (p - s) (t - p) / 4 with hρ
  have hρ0 : 0 < ρ := by have := lt_min (sub_pos.2 hsp) (sub_pos.2 hpt); positivity
  have hρ1 : 4 * ρ ≤ p - s := by linarith [min_le_left (p - s) (t - p)]
  have hρ2 : 4 * ρ ≤ t - p := by linarith [min_le_right (p - s) (t - p)]
  obtain ⟨r, hr, hpr⟩ := hD.exists_dist_lt p hρ0
  have hpr' := abs_lt.1 (Real.dist_eq p r ▸ hpr)
  have hball : Metric.ball r (2 * ρ) ⊆ Icc s t := fun x hx ↦ by
    have := abs_lt.1 (Real.dist_eq x r ▸ Metric.mem_ball.1 hx)
    constructor <;> linarith
  have hsI : s ∈ Ioo a b := hst ⟨le_rfl, (hsp.trans hpt).le⟩
  have htI : t ∈ Ioo a b := hst ⟨(hsp.trans hpt).le, le_rfl⟩
  obtain ⟨M₁, h₁⟩ := hup s ⟨hs, hsI⟩
  obtain ⟨M₂, h₂⟩ := hup t ⟨ht, htI⟩
  obtain ⟨m, hm⟩ := hlow r ⟨hr, hst (hball (Metric.mem_ball_self (by positivity)))⟩
  set M := max |max M₁ M₂| (|2 * m| + |max M₁ M₂|) with hM
  refine ⟨(2 * M / ρ).toNNReal, Metric.ball r (2 * ρ - ρ), Metric.isOpen_ball.mem_nhds (by simpa [two_mul] using hpr),
    (Metric.ball_subset_ball (by linarith)).trans (hball.trans hst), ?_⟩
  filter_upwards [hF, h₁, h₂, hm] with i hi h₁ h₂ hm
  have hle (x) (hx : x ∈ Metric.ball r (2 * ρ)) : F i x ≤ max M₁ M₂ :=
    (hi.le_max_of_mem_Icc hsI htI (hball hx)).trans (max_le_max h₁ h₂)
  refine (hi.subset (hball.trans hst) (convex_ball _ _)).lipschitzOnWith_of_abs_le hρ0 fun x hx ↦ ?_
  -- the reflection of `x` in `r` gives the lower bound
  have hx' : 2 * r - x ∈ Metric.ball r (2 * ρ) := by
    rw [Real.dist_eq] at hx
    rwa [Metric.mem_ball, Real.dist_eq, show 2 * r - x - r = -(x - r) by ring, abs_neg]
  have hc := hi.2 (hst (hball hx)) (hst (hball hx')) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 * r - x) = r by simp only [smul_eq_mul]; ring] at hc
  simp only [smul_eq_mul] at hc
  refine abs_le.2 ⟨?_, (hle x hx).trans ((le_abs_self _).trans (le_max_left _ _))⟩
  linarith [hle _ hx', le_max_right |max M₁ M₂| (|2 * m| + |max M₁ M₂|), neg_abs_le (2 * m),
    le_abs_self (max M₁ M₂)]

/-- **The lower bound.** Convex functions with `g ≤ liminf F i` at a dense set of points of `(a, b)`, `g` continuous,
and bounded above at each of these points, satisfy `g - ε ≤ F i` eventually, uniformly on each compact subset. -/
theorem eventually_ge_of_dense (hD : Dense D) (hF : ∀ᶠ i in l, ConvexOn ℝ (Ioo a b) (F i))
    (hg : ContinuousOn g (Ioo a b)) (hup : ∀ q ∈ D ∩ Ioo a b, ∃ M : ℝ, ∀ᶠ i in l, F i q ≤ M)
    (h : ∀ q ∈ D ∩ Ioo a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, g q - ε ≤ F i q)
    (hK : IsCompact K) (hKab : K ⊆ Ioo a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, g x - ε ≤ F i x := by
  refine eventually_forall_mem_of_local hK fun p hp ↦ ?_
  have hab : Ioo a b ∈ 𝓝 p := isOpen_Ioo.mem_nhds (hKab hp)
  obtain ⟨L, V, hV, -, hL⟩ :=
    exists_lipschitzOnWith_nhds hD hF hup (fun q hq ↦ ⟨_, h q hq 1 one_pos⟩) (hKab hp)
  have hgp := Metric.continuousAt_iff'.1 (hg.continuousAt hab) (ε / 4) (by positivity)
  have hδ : 0 < ε / (8 * (L + 1)) := by positivity
  set W := V ∩ (Ioo a b ∩ {x | dist (g x) (g p) < ε / 4}) ∩ Metric.ball p (ε / (8 * (L + 1))) with hW
  have hWn : W ∈ 𝓝 p := inter_mem (inter_mem hV (inter_mem hab hgp)) (Metric.ball_mem_nhds _ hδ)
  obtain ⟨r, hr, t, -, hrp, hpt, hrt⟩ := exists_dense_btwn hD hWn
  have hrW : r ∈ W := hrt ⟨le_rfl, (hrp.trans hpt).le⟩
  refine ⟨W, hWn, ?_⟩
  filter_upwards [hL, h r ⟨hr, hrW.1.2.1⟩ (ε / 4) (by positivity)] with i hi h1 x hx
  have h2 := hi.dist_le_mul r hrW.1.1 x hx.1.1
  have h3 : dist r x ≤ 2 * (ε / (8 * (L + 1))) := by
    linarith [dist_triangle_right r x p, Metric.mem_ball.1 hrW.2, Metric.mem_ball.1 hx.2]
  have h4 : (L : ℝ) * dist r x ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left h3 L.coe_nonneg).trans ?_
    rw [show (L : ℝ) * (2 * (ε / (8 * (L + 1)))) = ε / 4 * (L / (L + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h5 := abs_lt.1 (Real.dist_eq _ _ ▸ hx.1.2.2 : |g x - g p| < ε / 4)
  have h6 := abs_lt.1 (Real.dist_eq _ _ ▸ hrW.1.2.2 : |g r - g p| < ε / 4)
  rw [Real.dist_eq] at h2
  linarith [(abs_le.1 (h2.trans h4)).2]

/-- **From dense orders to all orders.** Convex functions on `(a, b)` which converge at a dense set converge at
every point, locally uniformly, and the limit is convex. -/
theorem exists_tendstoLocallyUniformlyOn_of_dense [l.NeBot] (hD : Dense D)
    (hF : ∀ᶠ i in l, ConvexOn ℝ (Ioo a b) (F i))
    (h : ∀ q ∈ D ∩ Ioo a b, ∃ y : ℝ, Tendsto (F · q) l (𝓝 y)) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ (Ioo a b) g ∧ TendstoLocallyUniformlyOn F g l (Ioo a b) := by
  have hup (q) (hq : q ∈ D ∩ Ioo a b) : ∃ M : ℝ, ∀ᶠ i in l, F i q ≤ M := by
    obtain ⟨y, hy⟩ := h q hq
    exact ⟨y + 1, hy.eventually (eventually_le_nhds (lt_add_one y))⟩
  have hlow (q) (hq : q ∈ D ∩ Ioo a b) : ∃ m : ℝ, ∀ᶠ i in l, m ≤ F i q := by
    obtain ⟨y, hy⟩ := h q hq
    exact ⟨y - 1, hy.eventually (eventually_ge_nhds (sub_one_lt y))⟩
  have hlim (p) (hp : p ∈ Ioo a b) : ∃ y : ℝ, Tendsto (F · p) l (𝓝 y) := by
    obtain ⟨L, V, hV, hVab, hL⟩ := exists_lipschitzOnWith_nhds hD hF hup hlow hp
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    have hδ : 0 < ε / (4 * (L + 1)) := by positivity
    obtain ⟨r, hr, t, -, hrp, hpt, hrt⟩ := exists_dense_btwn hD (inter_mem hV (Metric.ball_mem_nhds p hδ))
    have hrV := hrt ⟨le_rfl, (hrp.trans hpt).le⟩
    obtain ⟨y, hy⟩ := h r ⟨hr, hVab hrV.1⟩
    refine ⟨Metric.ball y (ε / 2), ?_, fun u hu v hv ↦ ?_⟩
    · change ∀ᶠ i in l, F i p ∈ Metric.ball y (ε / 2)
      filter_upwards [hL, hy.eventually (Metric.ball_mem_nhds y (show 0 < ε / 4 by positivity))] with i hi hyi
      have h1 := hi.dist_le_mul p (mem_of_mem_nhds hV) r hrV.1
      have h2 : (L : ℝ) * dist p r ≤ ε / 4 := by
        refine (mul_le_mul_of_nonneg_left (dist_comm p r ▸ (Metric.mem_ball.1 hrV.2).le) L.coe_nonneg).trans ?_
        rw [show (L : ℝ) * (ε / (4 * (L + 1))) = ε / 4 * (L / (L + 1)) by field_simp]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      exact Metric.mem_ball.2 (by linarith [dist_triangle (F i p) (F i r) y, Metric.mem_ball.1 hyi])
    · linarith [dist_triangle_right u v y, Metric.mem_ball.1 hu, Metric.mem_ball.1 hv]
  choose! g hg using hlim
  have hconv := convexOn_of_tendsto hF hg
  have hgc := hconv.continuousOn isOpen_Ioo
  refine ⟨g, hconv, (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioo).2 fun K hKab hK ↦
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  have hd (q) (hq : q ∈ D ∩ Ioo a b) (ε : ℝ) (hε : 0 < ε) :=
    (hg q hq.2).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [eventually_le_of_dense hD hF hgc (fun q hq ε hε ↦ (hd q hq ε hε).mono fun i hi ↦ by
      linarith [(abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 hi)).2]) hK hKab (half_pos hε),
    eventually_ge_of_dense hD hF hgc hup (fun q hq ε hε ↦ (hd q hq ε hε).mono fun i hi ↦ by
      linarith [(abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 hi)).1]) hK hKab (half_pos hε)] with i h1 h2 x hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1 x hx, h2 x hx]

end ScalarMultifractal.Pressure.Exponent
