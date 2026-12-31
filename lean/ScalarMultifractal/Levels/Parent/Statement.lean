module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# One parent: eligible cells, relaxed eligible cells and the tested orders

Source: `sections/07-levels.tex:85-99` (Proposition 7.5 and Step 1 of its proof). A mass is a function of
sets. The cell `I` is `c + □_{-m}`; so `81 I = c + □_{4-m}` and `27 I = c + □_{3-m}`, and for a cell `Q` of
scale `n` one has `81 Q = Q's centre + □_{n+4}`. The definitions are those of the statement of the
proposition, with the constants as parameters.
-/

public section

open Homogenization AnomalousScaling Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Levels.Parent

variable {d : ℕ}

/-- `K₀ = 4 · 81^d`. -/
@[expose] noncomputable def doublingConst (d : ℕ) : ℝ := 4 * 81 ^ d

/-- `L = ⌊√m⌋`. -/
@[expose] noncomputable def parentDepth (m : ℕ) : ℕ := ⌊Real.sqrt m⌋₊

/-- `n = -m - L`, the scale of the children. -/
@[expose] noncomputable def childScale (m : ℕ) : ℤ := -((m : ℤ) + parentDepth m)

/-- `k_prep = ⌈(log(m + 1))²⌉`. -/
@[expose] noncomputable def prepDepth (m : ℕ) : ℕ := ⌈Real.log ((m : ℝ) + 1) ^ 2⌉₊

/-- The cell `c + □_{-m}` is *eligible* for `μ`: `μ(I) ≥ 3^{-Hm}` and `μ(81 I) ≤ K₀ μ(I)`. -/
@[expose] def Eligible (H : ℝ) (μ : Set (Vec d) → ℝ≥0∞) (c : Vec d) (m : ℕ) : Prop :=
  ENNReal.ofReal ((3 : ℝ) ^ (-(H * m))) ≤ μ (cube c (-(m : ℤ))) ∧
    μ (cube c (4 - (m : ℤ))) ≤ ENNReal.ofReal (doublingConst d) * μ (cube c (-(m : ℤ)))

/-- The cell `c + □_{-m}` is *relaxed eligible* for `μ`: `μ(I) ≥ 3^{-Hm} / 2` and
`μ(81 I) ≤ 2 K₀ μ(I)`. -/
@[expose] def RelaxedEligible (H : ℝ) (μ : Set (Vec d) → ℝ≥0∞) (c : Vec d) (m : ℕ) : Prop :=
  ENNReal.ofReal (1 / 2 * (3 : ℝ) ^ (-(H * m))) ≤ μ (cube c (-(m : ℤ))) ∧
    μ (cube c (4 - (m : ℤ))) ≤ ENNReal.ofReal (2 * doublingConst d) * μ (cube c (-(m : ℤ)))

/-- The cell `I = c + □_{-m}` has at least `3^{rL}` children: cells `Q` of scale `-m - L` in `27 I`,
with pairwise disjoint closures of `81 Q`, contained in `27 I`, with
`3^{-(t+δ)L} ≤ μ(Q)/μ(I) ≤ 3^{-(t-δ)L}` and `μ(81 Q) ≤ κ μ(Q)`. -/
@[expose] def HasChildren (μ : Set (Vec d) → ℝ≥0∞) (c : Vec d) (m : ℕ) (r t δ κ : ℝ) : Prop :=
  ∃ 𝒬 : Finset (Fin d → ℤ), (3 : ℝ) ^ (r * parentDepth m) ≤ 𝒬.card ∧
    (𝒬 : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun z ↦ closure (cube (latticePt (childScale m) z) (childScale m + 4))) ∧
    ∀ z ∈ 𝒬,
      cube (latticePt (childScale m) z) (childScale m) ⊆ cube c (3 - (m : ℤ)) ∧
      closure (cube (latticePt (childScale m) z) (childScale m + 4)) ⊆ cube c (3 - (m : ℤ)) ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-((t + δ) * parentDepth m))) ≤
        μ (cube (latticePt (childScale m) z) (childScale m)) / μ (cube c (-(m : ℤ))) ∧
      μ (cube (latticePt (childScale m) z) (childScale m)) / μ (cube c (-(m : ℤ))) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((t - δ) * parentDepth m))) ∧
      μ (cube (latticePt (childScale m) z) (childScale m + 4)) ≤
        ENNReal.ofReal κ * μ (cube (latticePt (childScale m) z) (childScale m))

/-- An eligible cell is relaxed eligible. -/
theorem Eligible.relaxed {H : ℝ} {μ : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ}
    (h : Eligible H μ c m) : RelaxedEligible H μ c m := by
  have h0 : (0 : ℝ) ≤ doublingConst d := by unfold doublingConst; positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(H * m)) := by positivity
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans h.1,
    h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)⟩

/-- Fewer children, a larger tolerance and a larger doubling constant. -/
theorem HasChildren.mono {μ : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ} {r r' t δ δ' κ κ' : ℝ}
    (h : HasChildren μ c m r t δ κ) (hr : r' ≤ r) (hδ : δ ≤ δ') (hκ : κ ≤ κ') :
    HasChildren μ c m r' t δ' κ' := by
  obtain ⟨𝒬, h1, h2, h3⟩ := h
  have hL : (0 : ℝ) ≤ parentDepth m := Nat.cast_nonneg _
  have hp {a b : ℝ} (hab : a ≤ b) : (3 : ℝ) ^ (a * parentDepth m) ≤ 3 ^ (b * parentDepth m) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hab hL)
  refine ⟨𝒬, (hp hr).trans h1, h2, fun z hz ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h3 z hz
  refine ⟨a1, a2, (ENNReal.ofReal_le_ofReal ?_).trans a3, a4.trans (ENNReal.ofReal_le_ofReal ?_),
    a5.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hκ) _)⟩
  · rw [← neg_mul, ← neg_mul]
    exact hp (by linarith)
  · rw [← neg_mul, ← neg_mul]
    exact hp (by linarith)

/-! ### The tolerance and the tested orders -/

/-- `δ = min{η, s} / (4(b + 1))`. -/
@[expose] noncomputable def tolerance (η s b : ℝ) : ℝ := min η s / (4 * (b + 1))

theorem tolerance_pos {η s b : ℝ} (hη : 0 < η) (hs : 0 < s) (hb : 0 < b) : 0 < tolerance η s b :=
  div_pos (lt_min hη hs) (by linarith)

/-- `(b + 1) δ ≤ η / 4`. -/
theorem add_one_mul_tolerance_le {η s b : ℝ} (hb : 0 < b) : (b + 1) * tolerance η s b ≤ η / 4 := by
  have h : (b + 1) * tolerance η s b = min η s / 4 := by
    have : b + 1 ≠ 0 := by linarith
    unfold tolerance
    field_simp
  rw [h]
  linarith [min_le_left η s]

/-- `(b + 1) δ ≤ s / 4`. -/
theorem add_one_mul_tolerance_le' {η s b : ℝ} (hb : 0 < b) :
    (b + 1) * tolerance η s b ≤ s / 4 := by
  rw [show tolerance η s b = tolerance s η b by rw [tolerance, tolerance, min_comm]]
  exact add_one_mul_tolerance_le hb

theorem tolerance_le {η s b : ℝ} (hη : 0 < η) (hs : 0 < s) (hb : 0 < b) :
    tolerance η s b ≤ η / 4 := by
  have h1 := add_one_mul_tolerance_le (η := η) (s := s) hb
  have h2 := mul_pos hb (tolerance_pos hη hs hb)
  linarith

/-- The relaxed conclusion of Step 1 implies the conclusion of the proposition, for the same mass. -/
theorem HasChildren.of_relaxed {μ : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ} {t η s b : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hb : 0 < b)
    (h : HasChildren μ c m (s - η / 2) t (tolerance η s b) (1 / 2 * doublingConst d)) :
    HasChildren μ c m (s - η) t η (doublingConst d) := by
  have h0 : (0 : ℝ) ≤ doublingConst d := by unfold doublingConst; positivity
  exact h.mono (by linarith) (by linarith [tolerance_le hη hs hb]) (by linarith)

/-- **The chords of `T` near `b`.** At an order `b ∈ (q₀, q₁)` at which `T` is differentiable there
is a step `ε` with `b ± ε ∈ (q₀, q₁)` such that the chords of `T` on `[b - ε, b]` and `[b, b + ε]`
have slopes within `δ/4` of `T'(b)`. -/
theorem exists_chord_step {T : ℝ → ℝ} {b q0 q1 δ : ℝ} (hb : b ∈ Set.Ioo q0 q1)
    (hT : DifferentiableAt ℝ T b) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ b - ε ∈ Set.Ioo q0 q1 ∧ b + ε ∈ Set.Ioo q0 q1 ∧
      |(T b - T (b - ε)) / ε - deriv T b| ≤ δ / 4 ∧
      |(T (b + ε) - T b) / ε - deriv T b| ≤ δ / 4 := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hT.hasDerivAt
  have h2 : ∀ᶠ y in 𝓝[≠] b, |slope T b y - deriv T b| < δ / 4 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 h1 (δ / 4) (by linarith)
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1
    (h2.and (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb.1 hb.2)))
  have hr2 : 0 < r / 2 := half_pos hr
  have hm : b - r / 2 ∈ Metric.ball b r ∩ {b}ᶜ := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr2]
      linarith
    · linarith [Set.mem_singleton_iff.1 h]
  have hp : b + r / 2 ∈ Metric.ball b r ∩ {b}ᶜ := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr2]
      linarith
    · linarith [Set.mem_singleton_iff.1 h]
  obtain ⟨m1, m2⟩ := h3 hm
  obtain ⟨p1, p2⟩ := h3 hp
  refine ⟨r / 2, hr2, m2, p2, ?_, ?_⟩
  · have e : (T b - T (b - r / 2)) / (r / 2) = slope T b (b - r / 2) := by
      rw [slope_def_field, sub_sub_cancel_left, div_neg, ← neg_div, neg_sub]
    rw [e]
    exact m1.le
  · have e : (T (b + r / 2) - T b) / (r / 2) = slope T b (b + r / 2) := by
      rw [slope_def_field, add_sub_cancel_left]
    rw [e]
    exact p1.le

/-- The values of `T` at `b ± ε`, from the slopes of the chords. -/
theorem abs_sub_chord_le {T : ℝ → ℝ} {b ε δ t : ℝ} (hε : 0 < ε)
    (h1 : |(T b - T (b - ε)) / ε - t| ≤ δ / 4) (h2 : |(T (b + ε) - T b) / ε - t| ≤ δ / 4) :
    |T (b - ε) - (T b - ε * t)| ≤ ε * (δ / 4) ∧ |T (b + ε) - (T b + ε * t)| ≤ ε * (δ / 4) := by
  constructor
  · have e : T (b - ε) - (T b - ε * t) = -(ε * ((T b - T (b - ε)) / ε - t)) := by
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left h1 hε.le
  · have e : T (b + ε) - (T b + ε * t) = ε * ((T (b + ε) - T b) / ε - t) := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left h2 hε.le

/-- The tested orders `{b - ε, b + ε, 2}`. -/
@[expose] noncomputable def testedOrders (b ε : ℝ) : Finset ℝ := {b - ε, b + ε, 2}

theorem mem_testedOrders {b ε b' : ℝ} :
    b' ∈ testedOrders b ε ↔ b' = b - ε ∨ b' = b + ε ∨ b' = 2 := by
  simp [testedOrders]

end ScalarMultifractal.Levels.Parent
