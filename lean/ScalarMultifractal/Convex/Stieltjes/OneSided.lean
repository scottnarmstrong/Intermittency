module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone

/-! # One-sided derivatives of a convex function

Limits, exceptional orders, supporting lines and stability under pointwise convergence of the
one-sided derivatives `derivWithin f (Ioi x) x` and `derivWithin f (Iio x) x` of a convex function
`f` at interior points of its domain. Mathlib has their existence, monotonicity and comparison with
slopes. Used in *The multifractal structure* for the pressure (`sections/07-levels.tex:140-160`,
`sections/10-typical.tex:58-66`, `sections/10b-heights.tex:36`); a concave `T` is treated as `-T`. -/

public section

open Set Filter Topology

namespace ScalarMultifractal.Convex.Stieltjes

variable {S : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}

/-- `f'_+(x) ≤ f'_-(y)` for `x < y`. -/
theorem rightDeriv_le_leftDeriv (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) (hy : y ∈ interior S)
    (hxy : x < y) : derivWithin f (Ioi x) x ≤ derivWithin f (Iio y) y :=
  (hf.rightDeriv_le_slope_of_mem_interior hx (interior_subset hy) hxy).trans
    (hf.slope_le_leftDeriv_of_mem_interior (interior_subset hx) hy hxy)

private theorem eventually_mem (hx : x ∈ interior S) (s : Set ℝ) :
    ∀ᶠ y in 𝓝[s] x, y ∈ interior S :=
  mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)

/-- An upper bound of `f'_+(x)` persists for some secant to the right of `x`. -/
private theorem exists_slope_lt (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) {c : ℝ}
    (hc : derivWithin f (Ioi x) x < c) : ∃ z ∈ interior S, x < z ∧ slope f x z < c := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx)
  obtain ⟨z, ⟨h1, h3⟩, h2⟩ := (((h.eventually_lt_const hc).and
    (eventually_mem hx _)).and self_mem_nhdsWithin).exists
  exact ⟨z, h3, h2, h1⟩

/-- A lower bound of `f'_-(x)` persists for some secant to the left of `x`. -/
private theorem exists_lt_slope (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) {c : ℝ}
    (hc : c < derivWithin f (Iio x) x) : ∃ z ∈ interior S, z < x ∧ c < slope f z x := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
    (hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx)
  obtain ⟨z, ⟨h1, h3⟩, h2⟩ := (((h.eventually_const_lt hc).and
    (eventually_mem hx _)).and self_mem_nhdsWithin).exists
  exact ⟨z, h3, h2, by rwa [slope_comm]⟩

/-- Joint stability: if `gᵢ → f` pointwise on `interior S` and `uᵢ → x`, an upper bound of `f'_+(x)`
is eventually one of `gᵢ'_+(uᵢ)`, for `gᵢ(uᵢ) → f(x)`. -/
private theorem eventually_rightDeriv_lt {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ} {u : ι → ℝ}
    (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i)) (hx : x ∈ interior S)
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) (hu : Tendsto u l (𝓝 x))
    (hgu : Tendsto (fun i ↦ g i (u i)) l (𝓝 (f x))) {c : ℝ}
    (hc : derivWithin f (Ioi x) x < c) :
    ∀ᶠ i in l, derivWithin (g i) (Ioi (u i)) (u i) < c := by
  obtain ⟨z, hz, hxz, hzc⟩ := exists_slope_lt hf hx hc
  have h : Tendsto (fun i ↦ slope (g i) (u i) z) l (𝓝 (slope f x z)) := by
    simp only [slope_def_field]
    exact ((hlim z hz).sub hgu).div (tendsto_const_nhds.sub hu) (sub_pos.2 hxz).ne'
  filter_upwards [h.eventually_lt_const hzc, hu.eventually_lt_const hxz,
    hu.eventually (isOpen_interior.mem_nhds hx)] with i h1 h2 h3
  exact ((hg i).rightDeriv_le_slope_of_mem_interior h3 (interior_subset hz) h2).trans_lt h1

private theorem eventually_lt_leftDeriv {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ} {u : ι → ℝ}
    (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i)) (hx : x ∈ interior S)
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) (hu : Tendsto u l (𝓝 x))
    (hgu : Tendsto (fun i ↦ g i (u i)) l (𝓝 (f x))) {c : ℝ}
    (hc : c < derivWithin f (Iio x) x) :
    ∀ᶠ i in l, c < derivWithin (g i) (Iio (u i)) (u i) := by
  obtain ⟨z, hz, hzx, hzc⟩ := exists_lt_slope hf hx hc
  have h : Tendsto (fun i ↦ slope (g i) z (u i)) l (𝓝 (slope f z x)) := by
    simp only [slope_def_field]
    exact (hgu.sub (hlim z hz)).div (hu.sub tendsto_const_nhds) (sub_pos.2 hzx).ne'
  filter_upwards [h.eventually_const_lt hzc, hu.eventually_const_lt hzx,
    hu.eventually (isOpen_interior.mem_nhds hx)] with i h1 h2 h3
  exact h1.trans_le ((hg i).slope_le_leftDeriv_of_mem_interior (interior_subset hz) h3 h2)

/-! ### One-sided limits -/

private theorem tendsto_self (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) (s : Set ℝ) :
    Tendsto f (𝓝[s] x) (𝓝 (f x)) :=
  (hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)).tendsto.mono_left
    nhdsWithin_le_nhds

/-- `f'_+` is right-continuous. -/
theorem tendsto_rightDeriv_nhdsGT (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) :
    Tendsto (fun y ↦ derivWithin f (Ioi y) y) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, eventually_mem hx _] with y hy hyS
    exact hc.trans_le (hf.monotoneOn_rightDeriv hx hyS (le_of_lt hy))
  · exact eventually_rightDeriv_lt (g := fun _ ↦ f) hf (fun _ ↦ hf) hx
      (fun _ _ ↦ tendsto_const_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_self hf hx _) hc

/-- `f'_-` is left-continuous. -/
theorem tendsto_leftDeriv_nhdsLT (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) :
    Tendsto (fun y ↦ derivWithin f (Iio y) y) (𝓝[<] x) (𝓝 (derivWithin f (Iio x) x)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact eventually_lt_leftDeriv (g := fun _ ↦ f) hf (fun _ ↦ hf) hx
      (fun _ _ ↦ tendsto_const_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_self hf hx _) hc
  · filter_upwards [self_mem_nhdsWithin, eventually_mem hx _] with y hy hyS
    exact (hf.monotoneOn_leftDeriv hyS hx (le_of_lt hy)).trans_lt hc

/-- The left limit of `f'_+` at `x` is `f'_-(x)`. -/
theorem tendsto_rightDeriv_nhdsLT (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) :
    Tendsto (fun y ↦ derivWithin f (Ioi y) y) (𝓝[<] x) (𝓝 (derivWithin f (Iio x) x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_leftDeriv_nhdsLT hf hx)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem hx _] with y hyS
    exact hf.leftDeriv_le_rightDeriv_of_mem_interior hyS
  · filter_upwards [self_mem_nhdsWithin, eventually_mem hx _] with y hy hyS
    exact rightDeriv_le_leftDeriv hf hyS hx hy

/-- The right limit of `f'_-` at `x` is `f'_+(x)`. -/
theorem tendsto_leftDeriv_nhdsGT (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) :
    Tendsto (fun y ↦ derivWithin f (Iio y) y) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rightDeriv_nhdsGT hf hx) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, eventually_mem hx _] with y hy hyS
    exact rightDeriv_le_leftDeriv hf hx hyS hy
  · filter_upwards [eventually_mem hx _] with y hyS
    exact hf.leftDeriv_le_rightDeriv_of_mem_interior hyS

/-! ### Differentiability orders and supporting lines -/

/-- `f` is differentiable where its one-sided derivatives agree. -/
theorem hasDerivAt_of_leftDeriv_eq_rightDeriv (hf : ConvexOn ℝ S f) (hx : x ∈ interior S)
    (h : derivWithin f (Iio x) x = derivWithin f (Ioi x) x) :
    HasDerivAt f (derivWithin f (Ioi x) x) x :=
  hasDerivAt_iff_tendsto_slope_left_right.2
    ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
      (h ▸ hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx),
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx)⟩

/-- A convex function is differentiable at all but countably many interior points. -/
theorem countable_not_differentiableAt (hf : ConvexOn ℝ S f) :
    {x ∈ interior S | ¬ DifferentiableAt ℝ f x}.Countable := by
  refine hf.monotoneOn_rightDeriv.countable_not_continuousWithinAt.mono ?_
  rintro x ⟨hx, hd⟩
  refine ⟨hx, fun hc ↦ hd (hasDerivAt_of_leftDeriv_eq_rightDeriv hf hx ?_).differentiableAt⟩
  have h := (hc.continuousAt (isOpen_interior.mem_nhds hx)).tendsto
  exact tendsto_nhds_unique (tendsto_rightDeriv_nhdsLT hf hx) (h.mono_left nhdsWithin_le_nhds)

/-- Differentiability orders are dense: every nonempty open subinterval of the domain has one. -/
theorem exists_differentiableAt_mem_Ioo (hf : ConvexOn ℝ S f) {r s : ℝ} (hrs : r < s)
    (hS : Ioo r s ⊆ interior S) : ∃ x ∈ Ioo r s, DifferentiableAt ℝ f x := by
  by_contra! h
  refine hrs.not_ge (Cardinal.Real.Ioo_countable_iff.1 ?_)
  refine (countable_not_differentiableAt hf).mono ?_
  intro x hx
  exact ⟨hS hx, h x hx⟩

/-- The slopes of the supporting lines at `x` are the points of `[f'_-(x), f'_+(x)]`. -/
theorem supportingLine_iff (hf : ConvexOn ℝ S f) (hx : x ∈ interior S) {t : ℝ} :
    (∀ y ∈ S, f x + t * (y - x) ≤ f y) ↔
      t ∈ Icc (derivWithin f (Iio x) x) (derivWithin f (Ioi x) x) := by
  constructor
  · intro h
    constructor
    · refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨z, hz, hzx, hcz⟩ := exists_lt_slope hf hx hc
      refine hcz.trans_le ?_
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hzx)]
      linarith [h z (interior_subset hz)]
    · refine le_of_forall_gt fun c hc ↦ ?_
      obtain ⟨z, hz, hxz, hcz⟩ := exists_slope_lt hf hx hc
      refine lt_of_le_of_lt ?_ hcz
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxz)]
      linarith [h z (interior_subset hz)]
  · rintro ⟨h1, h2⟩ y hy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have h := h2.trans (hf.rightDeriv_le_slope_of_mem_interior hx hy hxy)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
      linarith
    · simp
    · have h := (hf.slope_le_leftDeriv_of_mem_interior hy hx hxy).trans h1
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at h
      linarith

/-! ### Pointwise limits of convex functions -/

section Limits

variable {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ}

/-- `limsup gᵢ'_+(x) ≤ f'_+(x)` if the convex `gᵢ` converge to `f` pointwise. -/
theorem eventually_rightDeriv_lt_of_tendsto (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) (hx : x ∈ interior S) {c : ℝ}
    (hc : derivWithin f (Ioi x) x < c) : ∀ᶠ i in l, derivWithin (g i) (Ioi x) x < c :=
  eventually_rightDeriv_lt hf hg hx hlim tendsto_const_nhds (hlim x hx) hc

/-- `liminf gᵢ'_-(x) ≥ f'_-(x)` if the convex `gᵢ` converge to `f` pointwise. -/
theorem eventually_lt_leftDeriv_of_tendsto (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) (hx : x ∈ interior S) {c : ℝ}
    (hc : c < derivWithin f (Iio x) x) : ∀ᶠ i in l, c < derivWithin (g i) (Iio x) x :=
  eventually_lt_leftDeriv hf hg hx hlim tendsto_const_nhds (hlim x hx) hc

/-- The right derivatives converge at every differentiability order of the limit. -/
theorem tendsto_rightDeriv_of_tendsto (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) (hx : x ∈ interior S)
    (hd : DifferentiableAt ℝ f x) :
    Tendsto (fun i ↦ derivWithin (g i) (Ioi x) x) l (𝓝 (deriv f x)) := by
  have hR := hd.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hL := hd.derivWithin (uniqueDiffWithinAt_Iio x)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦
    eventually_rightDeriv_lt_of_tendsto hf hg hlim hx (hR ▸ hc)⟩
  filter_upwards [eventually_lt_leftDeriv_of_tendsto hf hg hlim hx (hL ▸ hc)] with i hi
  exact hi.trans_le ((hg i).leftDeriv_le_rightDeriv_of_mem_interior hx)

/-- Derivatives of differentiable convex functions converge at every differentiability order of the
limit. -/
theorem tendsto_deriv_of_tendsto (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) (hx : x ∈ interior S)
    (hd : DifferentiableAt ℝ f x) (hgd : ∀ i, DifferentiableAt ℝ (g i) x) :
    Tendsto (fun i ↦ deriv (g i) x) l (𝓝 (deriv f x)) :=
  (tendsto_rightDeriv_of_tendsto hf hg hlim hx hd).congr fun i ↦
    (hgd i).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- On `[r, s] ⊆ interior S` all one-sided derivatives are eventually bounded, uniformly. -/
theorem exists_eventually_abs_oneSidedDeriv_le (hf : ConvexOn ℝ S f)
    (hg : ∀ i, ConvexOn ℝ S (g i))
    (hlim : ∀ z ∈ interior S, Tendsto (fun i ↦ g i z) l (𝓝 (f z))) {r s : ℝ}
    (hr : r ∈ interior S) (hs : s ∈ interior S) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ Icc r s,
      |derivWithin (g i) (Iio x) x| ≤ C ∧ |derivWithin (g i) (Ioi x) x| ≤ C := by
  set A := derivWithin f (Iio r) r - 1
  set B := derivWithin f (Ioi s) s + 1
  refine ⟨max |A| |B|, ?_⟩
  filter_upwards [eventually_lt_leftDeriv_of_tendsto hf hg hlim hr (sub_one_lt _),
    eventually_rightDeriv_lt_of_tendsto hf hg hlim hs (lt_add_one _)] with i hA hB x hx
  have hxS : x ∈ interior S := hf.1.interior.ordConnected.out hr hs hx
  have h1 := (hg i).monotoneOn_leftDeriv hr hxS hx.1
  have h2 := (hg i).leftDeriv_le_rightDeriv_of_mem_interior hxS
  have h3 := (hg i).monotoneOn_rightDeriv hxS hs hx.2
  dsimp only at h1 h3
  exact ⟨abs_le_max_abs_abs (hA.le.trans h1) (h2.trans (h3.trans hB.le)),
    abs_le_max_abs_abs (hA.le.trans (h1.trans h2)) (h3.trans hB.le)⟩

end Limits

end ScalarMultifractal.Convex.Stieltjes
