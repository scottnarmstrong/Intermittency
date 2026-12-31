module

public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.SpecialFunctions.Log.Base
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.Addresses.Radii
import ScalarMultifractal.Levels.Sets.Schedule
import ScalarMultifractal.Levels.Sets.Tree

/-!
# A tree of cells in an exact level set

Source: `sections/07-levels.tex:152-160` (proof of Theorem 3.7, "The tree", "Exact local dimension" and "A Frostman
measure"), for one measure `μ`. Every eligible cell of large scale in a set `R` has many children at the slope `tL`
and at the slope `tR`. The generations of the tree use the two slopes in the proportions which give the slope
`t ∈ [tR, tL]`. The limit points of the paths have local dimension `t`, and the equally split measure on them has
dimension at least `b t - τ`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Levels.Sets

open Parent

/-- A property which holds for every fixed tolerance at all large scales holds at all large scales for
tolerances which tend to zero. -/
theorem exists_tolerance {Q : ℕ → ℝ → Prop} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, Q m ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m in atTop, Q m (e m) := by
  classical
  have h1 (k : ℕ) := eventually_atTop.1 (h (1 / ((k : ℝ) + 1)) (by positivity))
  choose N hN using h1
  let k (m : ℕ) : ℕ := Nat.findGreatest (fun k ↦ N k ≤ m) m
  refine ⟨fun m ↦ 1 / ((k m : ℝ) + 1), ?_, ?_⟩
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 fun K ↦ ?_)
    filter_upwards [eventually_ge_atTop (max K (N K))] with m hm
    exact Nat.le_findGreatest ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)
  · filter_upwards [eventually_ge_atTop (N 0)] with m hm
    exact hN _ m (Nat.findGreatest_spec (P := fun k ↦ N k ≤ m) (Nat.zero_le m) hm)

variable {d : ℕ}

private theorem ofReal_three_mul (x y : ℝ) : ENNReal.ofReal ((3 : ℝ) ^ x) * ENNReal.ofReal ((3 : ℝ) ^ y) =
    ENNReal.ofReal ((3 : ℝ) ^ (x + y)) := by
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by norm_num)]

private theorem ofReal_three_le {x y : ℝ} (h : x ≤ y) :
    ENNReal.ofReal ((3 : ℝ) ^ x) ≤ ENNReal.ofReal ((3 : ℝ) ^ y) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)

private theorem zpow_four_sub (m : ℕ) : (3 : ℝ) ^ (4 - (m : ℤ)) = 81 * 3 ^ (-(m : ℤ)) := by
  rw [sub_eq_add_neg, zpow_add₀ three_ne_zero]; norm_num

private theorem zpow_three_sub (m : ℕ) : (3 : ℝ) ^ (3 - (m : ℤ)) = 27 * 3 ^ (-(m : ℤ)) := by
  rw [sub_eq_add_neg, zpow_add₀ three_ne_zero]; norm_num

/-- The balls about a point of `closure 27 I`. -/
private theorem ball_subset_cube {c x : Vec d} {m : ℕ} (hx : x ∈ closure (cube c (3 - (m : ℤ)))) :
    Metric.ball x (3 ^ (-(m : ℤ))) ⊆ cube c (4 - (m : ℤ)) ∧
      cube c (-(m : ℤ)) ⊆ Metric.ball x (15 * 3 ^ (-(m : ℤ))) := by
  have h3 : (0 : ℝ) < 3 ^ (-(m : ℤ)) := by positivity
  rw [Dimension.closure_cube_eq, zpow_three_sub] at hx
  constructor
  · rw [Dimension.cube_eq_ball, zpow_four_sub]
    exact Metric.ball_subset_ball' (by linarith [Metric.mem_closedBall.1 hx])
  · rw [Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball' (by linarith [Metric.mem_closedBall'.1 hx])

/-- **The children of one node.** The masses of the children are real powers of three times the
mass of the parent. -/
private theorem exists_children {μ : Measure (Vec d)} [IsFiniteMeasure μ] {H u e r : ℝ} {R : Set (Vec d)}
    {m : ℕ} {z : Fin d → ℤ} (hH : u + e ≤ H) (hR : closure (cube (latticePt (-(m : ℤ)) z) (4 - (m : ℤ))) ⊆ R)
    (he : Eligible H μ (latticePt (-(m : ℤ)) z) m)
    (h : HasChildren μ (latticePt (-(m : ℤ)) z) m r u e (doublingConst d)) {m' : ℕ}
    (hm' : m' = m + parentDepth m) {N : ℕ} (hN : N = ⌈(3 : ℝ) ^ (r * parentDepth m)⌉₊) :
    ∃ f : Fin N → Fin d → ℤ,
      (∀ i, closure (cube (latticePt (-(m' : ℤ)) (f i)) (4 - (m' : ℤ))) ⊆
          closure (cube (latticePt (-(m : ℤ)) z) (3 - (m : ℤ))) ∧
        closure (cube (latticePt (-(m' : ℤ)) (f i)) (4 - (m' : ℤ))) ⊆ R ∧
        Eligible H μ (latticePt (-(m' : ℤ)) (f i)) m' ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-((u + e) * parentDepth m))) * μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) ≤
          μ (cube (latticePt (-(m' : ℤ)) (f i)) (-(m' : ℤ))) ∧
        μ (cube (latticePt (-(m' : ℤ)) (f i)) (-(m' : ℤ))) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-((u - e) * parentDepth m))) * μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)))) ∧
      ∀ i i', i ≠ i' → Disjoint (closure (cube (latticePt (-(m' : ℤ)) (f i)) (4 - (m' : ℤ))))
        (closure (cube (latticePt (-(m' : ℤ)) (f i')) (4 - (m' : ℤ)))) := by
  have hs : childScale m = -(m' : ℤ) := by rw [childScale, hm']; push_cast; rfl
  have hs4 : -(m' : ℤ) + 4 = 4 - (m' : ℤ) := by ring
  obtain ⟨𝒬, h1, h2, h3⟩ := h
  rw [hs, hs4] at h2 h3
  have hc : N ≤ 𝒬.card := hN ▸ Nat.ceil_le.2 h1
  have h0 : μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (by positivity)).trans_le he.1).ne'
  let g (i : Fin N) := 𝒬.equivFin.symm (Fin.castLE hc i)
  refine ⟨fun i ↦ (g i).1, fun i ↦ ?_, fun i i' hne ↦ h2 (g i).2 (g i').2 fun h ↦ hne ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h3 _ (g i).2
    rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl (measure_ne_top _ _))] at a3
    rw [ENNReal.div_le_iff h0 (measure_ne_top _ _)] at a4
    have hsub : cube (latticePt (-(m : ℤ)) z) (3 - (m : ℤ)) ⊆ cube (latticePt (-(m : ℤ)) z) (4 - (m : ℤ)) := by
      rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
      exact Metric.ball_subset_ball (by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 3 - (m : ℤ) ≤ 4 - m)
        linarith)
    refine ⟨a2.trans subset_closure, a2.trans (hsub.trans (subset_closure.trans hR)), ⟨?_, a5⟩, a3, a4⟩
    refine le_trans ?_ ((mul_le_mul_right he.1 _).trans a3)
    rw [ofReal_three_mul]
    refine ofReal_three_le ?_
    have hL : (0 : ℝ) ≤ parentDepth m := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hH hL
    rw [hm']
    push_cast
    linarith
  · exact Fin.castLE_injective hc (𝒬.equivFin.symm.injective (Subtype.ext h))

/-- **The tree in a level set.** Let `tR ≤ t ≤ tL < H`, and suppose that for `u = tL` and `u = tR` and
every `ε > 0` all eligible cells of large scale with centre in `R` have at least `3^{(b u - τ - ε) L}`
children with the slope `u` and the tolerance `ε`. If there are eligible cells `I` of arbitrarily large
scale with `closure 81 I ⊆ R`, and `R` lies in the open set `V`, there is a measure on a compact subset
`Λ` of the exact level set of `t` in `V`, with total mass one on `Λ` and uniform dimension at least
`b t - τ`. -/
theorem exists_measure_exactLevelSet (μ : Measure (Vec d)) [IsFiniteMeasure μ] {H b τ tL tR t : ℝ}
    (hRt : tR ≤ t) (htL : t ≤ tL) (hH : tL < H) {R V : Set (Vec d)} (hV : IsOpen V) (hRV : R ⊆ V)
    (hch : ∀ u : ℝ, u = tL ∨ u = tR → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ z : Fin d → ℤ,
      latticePt (-(m : ℤ)) z ∈ R → Eligible H μ (latticePt (-(m : ℤ)) z) m →
        HasChildren μ (latticePt (-(m : ℤ)) z) m (b * u - τ - ε) u ε (doublingConst d))
    (hst : ∃ᶠ m : ℕ in atTop, ∃ z : Fin d → ℤ, Eligible H μ (latticePt (-(m : ℤ)) z) m ∧
      closure (cube (latticePt (-(m : ℤ)) z) (4 - (m : ℤ))) ⊆ R) :
    ∃ (ϖ : Measure (Vec d)) (Λ : Set (Vec d)), IsCompact Λ ∧ ϖ Λ = 1 ∧ Λ ⊆ exactLevelSet μ t V hV ∧
      ∀ s : ℝ, s < b * t - τ →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Λ, ϖ (Metric.ball x r) ≤ ENNReal.ofReal r ^ s := by
  obtain ⟨e, he0, heQ⟩ := exists_tolerance (fun ε hε ↦ (hch tL (.inl rfl) ε hε).and (hch tR (.inr rfl) ε hε))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (heQ.and (he0.eventually_lt_const (sub_pos.2 hH)))
  obtain ⟨m₀, ⟨z₀, hz₀, hz₀R⟩, hm₀⟩ := (hst.and_eventually (eventually_ge_atTop (max M 1))).exists
  obtain ⟨m, u, hm0, hm, hu, hE⟩ := exists_schedule m₀ hRt htL
  subst hm0
  have h1 : 1 ≤ m 0 := (le_max_right _ _).trans hm₀
  have hmM (j : ℕ) : M ≤ m j :=
    ((le_max_left _ _).trans hm₀).trans (schedule_mono hm (Nat.zero_le j))
  let L (j : ℕ) : ℝ := parentDepth (m j)
  let S (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, u i * L i
  let U (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, e (m i) * L i
  let I (j : ℕ) (z : Fin d → ℤ) : Set (Vec d) := cube (latticePt (-(m j : ℤ)) z) (-(m j : ℤ))
  let B (j : ℕ) (z : Fin d → ℤ) : Set (Vec d) := closure (cube (latticePt (-(m j : ℤ)) z) (4 - (m j : ℤ)))
  let C (j : ℕ) (z : Fin d → ℤ) : Set (Vec d) := closure (cube (latticePt (-(m j : ℤ)) z) (3 - (m j : ℤ)))
  let N (j : ℕ) : ℕ := ⌈(3 : ℝ) ^ ((b * u j - τ - e (m j)) * L j)⌉₊
  let P (j : ℕ) (z : Fin d → ℤ) : Prop := B j z ⊆ R ∧ Eligible H μ (latticePt (-(m j : ℤ)) z) (m j) ∧
    ENNReal.ofReal ((3 : ℝ) ^ (-(S j + U j))) * μ (I 0 z₀) ≤ μ (I j z) ∧
    μ (I j z) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(S j - U j))) * μ (I 0 z₀)
  have h3 (j : ℕ) : (0 : ℝ) < 3 ^ (-(m j : ℤ)) := by positivity
  have hP0 : P 0 z₀ := ⟨hz₀R, hz₀, by simp [S, U], by simp [S, U]⟩
  have hcen (j : ℕ) (z : Fin d → ℤ) : latticePt (-(m j : ℤ)) z ∈ B j z := by
    simp only [B, Dimension.closure_cube_eq]
    exact Metric.mem_closedBall_self (by positivity)
  have step (j : ℕ) (z : Fin d → ℤ) (hz : P j z) : ∃ f : Fin (N j) → Fin d → ℤ,
      (∀ i, P (j + 1) (f i) ∧ B (j + 1) (f i) ⊆ C j z) ∧
      ∀ i i', i ≠ i' → Disjoint (B (j + 1) (f i)) (B (j + 1) (f i')) := by
    obtain ⟨⟨hQL, hQR⟩, hQe⟩ := hM (m j) (hmM j)
    have hc := hz.1 (hcen j z)
    have hk : HasChildren μ (latticePt (-(m j : ℤ)) z) (m j) (b * u j - τ - e (m j)) (u j) (e (m j))
        (doublingConst d) := by
      rcases hu j with h | h <;> rw [h]
      · exact hQL z hc hz.2.1
      · exact hQR z hc hz.2.1
    have huH : u j + e (m j) ≤ H := by rcases hu j with h | h <;> rw [h] <;> linarith
    obtain ⟨f, hf, hfd⟩ := exists_children huH hz.1 hz.2.1 hk (hm j) (N := N j) rfl
    refine ⟨f, fun i ↦ ?_, hfd⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hf i
    refine ⟨⟨a2, a3, ?_, ?_⟩, a1⟩
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_right hz.2.2.1 _).trans a4)
      rw [← mul_assoc, ofReal_three_mul]
      simp only [S, U, Finset.sum_range_succ, L]
      congr 3
      ring
    · refine (a5.trans (mul_le_mul_right hz.2.2.2 _)).trans (le_of_eq ?_)
      rw [← mul_assoc, ofReal_three_mul]
      simp only [S, U, Finset.sum_range_succ, L]
      congr 3
      ring
  have hD0 : Tendsto (fun j ↦ (3 : ℝ) ^ (4 - (m j : ℤ))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)).comp
      (tendsto_schedule h1 hm)).const_mul 81
    rw [mul_zero] at h
    refine h.congr fun j ↦ ?_
    rw [zpow_four_sub, zpow_neg, zpow_natCast, Function.comp_apply, inv_pow]
  obtain ⟨ϖ, Λ, hΛ, hϖ, hpath, hball⟩ := exists_tree_measure N
    (fun j ↦ Nat.ceil_pos.2 (by positivity)) P B C (fun j ↦ 3 ^ (-(m j : ℤ))) _ hD0 h3
    (fun _ _ ↦ isClosed_closure) (fun j z ↦ ⟨_, hcen j z⟩)
    (fun j z x hx y hy ↦ by
      simp only [B, Dimension.closure_cube_eq, Metric.mem_closedBall] at hx hy
      linarith [dist_triangle_right x y (latticePt (-(m j : ℤ)) z)])
    (fun j z x hx ↦ (ball_subset_cube hx).1.trans subset_closure) hP0 step
  -- the errors
  have hμ0 : μ (I 0 z₀) ≠ 0 := ((ENNReal.ofReal_pos.2 (by positivity)).trans_le hz₀.1).ne'
  have hK0 : 0 < doublingConst d := by unfold doublingConst; positivity
  have hpow {x : ℝ} (hx : 0 < x) : x = (3 : ℝ) ^ Real.logb 3 x :=
    (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
  have hμ1 : μ (I 0 z₀) = ENNReal.ofReal ((3 : ℝ) ^ Real.logb 3 (μ (I 0 z₀)).toReal) := by
    rw [← hpow (ENNReal.toReal_pos hμ0 (measure_ne_top _ _)), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  set l := Real.logb 3 (μ (I 0 z₀)).toReal
  set k := Real.logb 3 (doublingConst d) with hk
  let C₁ := (1 + |b|) * (tL - tR)
  let C₂ := |l| + |k| + |t * m 0| + |(b * t - τ) * m 0|
  let ρ (j : ℕ) : ℝ := C₁ * Real.sqrt (m j) + U j + C₂
  have hρ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in atTop, ρ j ≤ δ * m j := eventually_error_le h1 hm he0 C₁ C₂ hδ
  have hS (j : ℕ) : S j = t * (m j - m 0) + ∑ i ∈ Finset.range j, (u i - t) * L i := by
    rw [← sum_parentDepth hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hEb (j : ℕ) : |b * ∑ i ∈ Finset.range j, (u i - t) * L i| ≤ |b| * ((tL - tR) * Real.sqrt (m j)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hE j) (abs_nonneg b)
  have hn0 (j : ℕ) : 0 ≤ (tL - tR) * Real.sqrt (m j) := (abs_nonneg _).trans (hE j)
  have hn1 (j : ℕ) := mul_nonneg (abs_nonneg b) (hn0 j)
  have hup (x) (hx : x ∈ Λ) (j : ℕ) :
      μ (Metric.ball x (3 ^ (-(m j : ℤ)))) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(t * m j - ρ j))) := by
    obtain ⟨z, -, hz⟩ := hpath x hx
    obtain ⟨⟨-, a1, -, a2⟩, a3⟩ := hz j
    refine (measure_mono (ball_subset_cube a3).1).trans (a1.2.trans ((mul_le_mul_right a2 _).trans ?_))
    rw [hpow hK0, hμ1, ofReal_three_mul, ofReal_three_mul]
    refine ofReal_three_le ?_
    have := (abs_le.1 (hE j)).1
    rw [hS]
    simp only [ρ, C₁, C₂]
    linarith [le_abs_self l, le_abs_self k, le_abs_self (t * m 0), abs_nonneg ((b * t - τ) * m 0), hn1 j]
  have hlow (x) (hx : x ∈ Λ) (j : ℕ) :
      ENNReal.ofReal ((3 : ℝ) ^ (-(t * m j + ρ j))) ≤ μ (Metric.ball x (15 * 3 ^ (-(m j : ℤ)))) := by
    obtain ⟨z, -, hz⟩ := hpath x hx
    obtain ⟨⟨-, -, a1, -⟩, a3⟩ := hz j
    refine le_trans ?_ (a1.trans (measure_mono (ball_subset_cube a3).2))
    rw [hμ1, ofReal_three_mul]
    refine ofReal_three_le ?_
    have := (abs_le.1 (hE j)).2
    rw [hS]
    simp only [ρ, C₁, C₂]
    linarith [neg_abs_le l, abs_nonneg k, neg_abs_le (t * m 0), abs_nonneg ((b * t - τ) * m 0), hn1 j]
  refine ⟨ϖ, Λ, hΛ, hϖ, fun x hx ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨z, hz0, hz⟩ := hpath x hx
    have hmono : Monotone fun r ↦ μ (Metric.ball x r) := fun _ _ h ↦ measure_mono (Metric.ball_subset_ball h)
    have g1 : (t : EReal) ≤ lowerLocalDim μ x := EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦
      Spectra.Addresses.le_lowerLocalDim_of_triadic one_pos
        (eventually_le_rpow_of_schedule h1 hm hmono hρ (hup x hx) (EReal.coe_lt_coe_iff.1 hs))
    have g2 : upperLocalDim μ x ≤ (t : EReal) := EReal.le_of_forall_lt_iff_le.1 fun s hs ↦
      Spectra.Addresses.upperLocalDim_le_of_scaled_triadic one_pos (by norm_num : (0 : ℝ) < 15)
        (eventually_rpow_le_of_schedule h1 hm hmono (by norm_num) hρ (hlow x hx) (EReal.coe_lt_coe_iff.1 hs))
    have g3 : lowerLocalDim μ x ≤ upperLocalDim μ x := liminf_le_limsup
    exact ⟨hRV ((hz 0).1.1 (closure_mono (by
      rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball, zpow_four_sub, zpow_three_sub]
      exact Metric.ball_subset_ball (by linarith [h3 0])) (hz 0).2)),
      le_antisymm (g3.trans g2) g1, le_antisymm g2 (g1.trans g3)⟩
  · let g (r : ℝ) : ℝ≥0∞ := ⨆ x ∈ Λ, ϖ (Metric.ball x r)
    have hg : Monotone g := fun _ _ h ↦ iSup₂_mono fun x _ ↦ measure_mono (Metric.ball_subset_ball h)
    have hgj (j : ℕ) : g (3 ^ (-(m j : ℤ))) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((b * t - τ) * m j - ρ j))) := by
      refine iSup₂_le fun x hx ↦ (hball x hx j).trans ?_
      have a1 (i : ℕ) : ((N i : ℝ≥0∞))⁻¹ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((b * u i - τ - e (m i)) * L i))) := by
        rw [Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
        refine ENNReal.inv_le_inv.2 ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      have a2 (n : ℕ) : ∏ i ∈ Finset.range n, ENNReal.ofReal ((3 : ℝ) ^ (-((b * u i - τ - e (m i)) * L i))) =
          ENNReal.ofReal ((3 : ℝ) ^ (-∑ i ∈ Finset.range n, (b * u i - τ - e (m i)) * L i)) := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.prod_range_succ, ih, ofReal_three_mul, Finset.sum_range_succ, neg_add]
      refine (Finset.prod_le_prod fun i _ ↦ a1 i).trans ((a2 j).trans_le (ofReal_three_le ?_))
      have a3 : ∑ i ∈ Finset.range j, (b * u i - τ - e (m i)) * L i = b * S j - τ * (m j - m 0) - U j := by
        rw [← sum_parentDepth hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have := (abs_le.1 (hEb j)).1
      rw [a3, hS]
      simp only [ρ, C₁, C₂]
      linarith [abs_nonneg l, abs_nonneg k, abs_nonneg (t * m 0), le_abs_self ((b * t - τ) * m 0), hn0 j]
    obtain ⟨s', hs1, hs2⟩ := exists_between hs
    refine (Spectra.Addresses.eventually_mass_le_rpow_of_triadic hg one_pos hs1
      (eventually_le_rpow_of_schedule h1 hm hg hρ hgj hs2)).mono fun r hr x hx ↦ ?_
    exact (le_iSup₂ (f := fun x (_ : x ∈ Λ) ↦ ϖ (Metric.ball x r)) x hx).trans hr

/-- **A lower bound of the dimension from a measure.** If `ϖ` has mass one on the compact set `Λ ⊆ G`, and for every `s < F`
the balls of small radius `r` with centre in `Λ` have mass at most `r^s`, then `dim_H G ≥ F`. -/
theorem le_hausdorffDim_of_measure {ϖ : Measure (Vec d)} {Λ G : Set (Vec d)} {F : ℝ} (hΛ : IsCompact Λ)
    (hϖ : ϖ Λ = 1) (hG : Λ ⊆ G) (h : ∀ s : ℝ, s < F →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Λ, ϖ (Metric.ball x r) ≤ ENNReal.ofReal r ^ s) :
    (F : EReal) ≤ hausdorffDim G := by
  have hpos : 0 < ϖ Λ := by rw [hϖ]; exact one_pos
  have hne : Λ.Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  refine le_trans ?_ (hausdorffDim_mono hG)
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦ ?_
  by_cases h0 : 0 ≤ s
  · obtain ⟨r₀, hr₀, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h s (EReal.coe_lt_coe_iff.1 hs))
    exact le_hausdorffDim_of_ballMass_le hΛ.measurableSet hpos h0 hr₀ fun x hx r hr' ↦ hr hr' x hx
  · exact (EReal.coe_nonpos.2 (not_le.1 h0).le).trans (hausdorffDim_nonneg hne)

end ScalarMultifractal.Levels.Sets
