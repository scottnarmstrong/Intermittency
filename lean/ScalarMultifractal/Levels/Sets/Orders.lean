module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import ScalarMultifractal.Convex.Stieltjes.OneSided

/-!
# Supergradients and differentiability orders of a concave function

Source: `sections/07-levels.tex:142-150` (proof of Theorem 3.7). If `t` is a supergradient of the concave `T`
at `b`, then `b' t - T(b') ≥ b t - T(b)` for every `b'`. Each one-sided derivative at `b` is the limit of the
derivatives at differentiability orders of a fixed countable set.
-/

public section

open Set Filter Topology
open ScalarMultifractal.Convex.Stieltjes

namespace ScalarMultifractal.Levels.Sets

variable {T : ℝ → ℝ} {a₀ a₁ b : ℝ}

private theorem mem_interior (hb : b ∈ Ioo a₀ a₁) : b ∈ interior (Icc a₀ a₁) := by
  rwa [interior_Icc]

private theorem derivWithin_neg_fun (s : Set ℝ) (x : ℝ) :
    derivWithin (fun y ↦ -T y) s x = -derivWithin T s x := derivWithin.fun_neg

/-- The supergradients of `T` at `b` are the slopes `t` with `b t - T(b) ≤ b' t - T(b')` for all `b'`. -/
theorem supergradient_iff (hT : ConcaveOn ℝ (Icc a₀ a₁) T) (hb : b ∈ Ioo a₀ a₁) {t : ℝ} :
    (∀ b' ∈ Icc a₀ a₁, b * t - T b ≤ b' * t - T b') ↔
      derivWithin T (Ioi b) b ≤ t ∧ t ≤ derivWithin T (Iio b) b := by
  have h := supportingLine_iff hT.neg (mem_interior hb) (t := -t)
  rw [show (-T) = fun y ↦ -T y from rfl, derivWithin_neg_fun, derivWithin_neg_fun, mem_Icc, neg_le_neg_iff,
    neg_le_neg_iff] at h
  rw [and_comm, ← h]
  refine forall₂_congr fun b' _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- `inf_{b' ∈ [q₀, q₁]} (b' t - T(b')) = b t - T(b)` for a supergradient `t` of `T` at `b ∈ [q₀, q₁]`. -/
theorem iInf_eq_of_supergradient (hT : ConcaveOn ℝ (Icc a₀ a₁) T) (hb : b ∈ Ioo a₀ a₁) {q₀ q₁ t : ℝ}
    (hq : Icc q₀ q₁ ⊆ Icc a₀ a₁) (hbq : b ∈ Icc q₀ q₁) (h₁ : derivWithin T (Ioi b) b ≤ t)
    (h₂ : t ≤ derivWithin T (Iio b) b) : (⨅ b' : Icc q₀ q₁, ((b' : ℝ) * t - T b')) = b * t - T b := by
  have h := (supergradient_iff hT hb).2 ⟨h₁, h₂⟩
  have : Nonempty (Icc q₀ q₁) := ⟨⟨b, hbq⟩⟩
  refine le_antisymm (ciInf_le ⟨b * t - T b, ?_⟩ (⟨b, hbq⟩ : Icc q₀ q₁)) (le_ciInf fun b' ↦ h b' (hq b'.2))
  rintro _ ⟨b', rfl⟩
  exact h b' (hq b'.2)

/-- `T'_-(b) ≤ d + sup_{b' ∈ J} |T'_+(b') - d|` for `b ∈ J`, and the supremum is finite. -/
theorem leftDeriv_le_iSup (hT : ConcaveOn ℝ (Icc a₀ a₁) T) {q₀ q₁ : ℝ} (h₀ : a₀ < q₀) (h₁ : q₁ < a₁)
    (hb : b ∈ Ioo q₀ q₁) (c : ℝ) :
    derivWithin T (Iio b) b ≤ c + ⨆ b' : Ioo q₀ q₁, |derivWithin T (Ioi (b' : ℝ)) b' - c| := by
  have hc := hT.neg
  have hi {x : ℝ} (hx : x ∈ Icc q₀ q₁) : x ∈ interior (Icc a₀ a₁) :=
    mem_interior ⟨h₀.trans_le hx.1, hx.2.trans_lt h₁⟩
  have hq : q₀ ≤ q₁ := (hb.1.trans hb.2).le
  have hbdd : BddAbove (range fun b' : Ioo q₀ q₁ ↦ |derivWithin T (Ioi (b' : ℝ)) b' - c|) := by
    refine ⟨max |derivWithin T (Ioi q₁) q₁ - c| |derivWithin T (Ioi q₀) q₀ - c|, ?_⟩
    rintro _ ⟨b', rfl⟩
    have g1 := hc.monotoneOn_rightDeriv (hi ⟨le_rfl, hq⟩) (hi (Ioo_subset_Icc_self b'.2)) b'.2.1.le
    have g2 := hc.monotoneOn_rightDeriv (hi (Ioo_subset_Icc_self b'.2)) (hi ⟨hq, le_rfl⟩) b'.2.2.le
    simp only [show (-T) = fun y ↦ -T y from rfl, derivWithin_neg_fun, neg_le_neg_iff] at g1 g2
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  obtain ⟨b', h1, h2⟩ := exists_between hb.1
  have hb' : b' ∈ Ioo q₀ q₁ := ⟨h1, h2.trans hb.2⟩
  have g := rightDeriv_le_leftDeriv hc (hi (Ioo_subset_Icc_self hb')) (hi (Ioo_subset_Icc_self hb)) h2
  simp only [show (-T) = fun y ↦ -T y from rfl, derivWithin_neg_fun, neg_le_neg_iff] at g
  linarith [le_ciSup hbdd ⟨b', hb'⟩, le_abs_self (derivWithin T (Ioi b') b' - c)]

/-- **Differentiability orders.** There is a countable set of differentiability orders in `(q₀, q₁)` such
that, for `u = T'_-(b)` and for `u = T'_+(b)`, some of its elements `b'` have `T'(b')` arbitrarily near `u`
and `b' T'(b') - T(b')` arbitrarily near `b u - T(b)`. -/
theorem exists_countable_orders (hT : ConcaveOn ℝ (Icc a₀ a₁) T) {q₀ q₁ : ℝ} (h₀ : a₀ < q₀) (h₁ : q₁ < a₁) :
    ∃ S : Set ℝ, S.Countable ∧ (∀ b' ∈ S, b' ∈ Ioo q₀ q₁ ∧ DifferentiableAt ℝ T b') ∧
      ∀ b ∈ Ioo q₀ q₁, ∀ u : ℝ, u = derivWithin T (Iio b) b ∨ u = derivWithin T (Ioi b) b →
        ∀ ε : ℝ, 0 < ε → ∃ b' ∈ S, |deriv T b' - u| < ε ∧
          |(b' * deriv T b' - T b') - (b * u - T b)| < ε := by
  have hc := hT.neg
  have hdn {x : ℝ} (h : DifferentiableAt ℝ (-T) x) : DifferentiableAt ℝ T x := by simpa using h.neg
  have key (r s : ℚ) : ∃ x : ℝ, (r : ℝ) < s → Ioo (r : ℝ) s ⊆ Ioo q₀ q₁ →
      x ∈ Ioo (r : ℝ) s ∧ DifferentiableAt ℝ T x := by
    by_cases h : (r : ℝ) < s ∧ Ioo (r : ℝ) s ⊆ Ioo q₀ q₁
    · obtain ⟨x, hx, hd⟩ := exists_differentiableAt_mem_Ioo hc h.1 (h.2.trans fun y hy ↦
        mem_interior ⟨h₀.trans hy.1, hy.2.trans h₁⟩)
      exact ⟨x, fun _ _ ↦ ⟨hx, hdn hd⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose x hx using key
  let S : Set ℝ := {y | (∃ p : ℚ × ℚ, x p.1 p.2 = y) ∧ y ∈ Ioo q₀ q₁ ∧ DifferentiableAt ℝ T y}
  have hdense {r s : ℝ} (hrs : r < s) (h : Ioo r s ⊆ Ioo q₀ q₁) : ∃ y ∈ S, y ∈ Ioo r s := by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hrs
    obtain ⟨p', hp3, hp4⟩ := exists_rat_btwn hp2
    have hsub : Ioo (p : ℝ) p' ⊆ Ioo r s := Ioo_subset_Ioo hp1.le hp4.le
    obtain ⟨g1, g2⟩ := hx p p' hp3 (hsub.trans h)
    exact ⟨_, ⟨⟨(p, p'), rfl⟩, h (hsub g1), g2⟩, hsub g1⟩
  refine ⟨S, (countable_range fun p : ℚ × ℚ ↦ x p.1 p.2).mono fun y hy ↦ hy.1, fun y hy ↦ hy.2, ?_⟩
  intro b hb u hu ε hε
  have hbi := mem_interior (a₀ := a₀) (a₁ := a₁) ⟨h₀.trans hb.1, hb.2.trans h₁⟩
  have hTb : Tendsto T (𝓝 b) (𝓝 (T b)) := by
    have := (hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hbi)).neg
    simpa [ContinuousAt] using this
  -- the limit along a one-sided neighbourhood
  have main {l : Filter ℝ} (hl : l ≤ 𝓝 b) (hS : ∃ᶠ y in l, y ∈ S)
      (h : Tendsto (fun y ↦ derivWithin T (Ioi y) y) l (𝓝 u)) :
      ∃ b' ∈ S, |deriv T b' - u| < ε ∧ |(b' * deriv T b' - T b') - (b * u - T b)| < ε := by
    have g := ((tendsto_id.mono_left hl).mul h).sub (hTb.mono_left hl)
    obtain ⟨y, hy, h1, h2⟩ := (hS.and_eventually ((Metric.tendsto_nhds.1 h ε hε).and
      (Metric.tendsto_nhds.1 g ε hε))).exists
    rw [hy.2.2.derivWithin (uniqueDiffWithinAt_Ioi y), Real.dist_eq] at h1 h2
    exact ⟨y, hy, h1, h2⟩
  rcases hu with rfl | rfl
  · refine main (l := 𝓝[<] b) nhdsWithin_le_nhds ?_ ?_
    · refine (nhdsLT_basis b).frequently_iff.2 fun r hr ↦ ?_
      obtain ⟨y, hy, h1, h2⟩ := hdense (max_lt hr hb.1) fun z hz ↦
        ⟨(le_max_right _ _).trans_lt hz.1, hz.2.trans hb.2⟩
      exact ⟨y, ⟨(le_max_left _ _).trans_lt h1, h2⟩, hy⟩
    · have := (tendsto_rightDeriv_nhdsLT hc hbi).neg
      simpa only [show (-T) = fun y ↦ -T y from rfl, derivWithin_neg_fun, neg_neg] using this
  · refine main (l := 𝓝[>] b) nhdsWithin_le_nhds ?_ ?_
    · refine (nhdsGT_basis b).frequently_iff.2 fun r hr ↦ ?_
      obtain ⟨y, hy, h1, h2⟩ := hdense (lt_min hr hb.2) fun z hz ↦
        ⟨hb.1.trans hz.1, hz.2.trans_le (min_le_right _ _)⟩
      exact ⟨y, ⟨h1, h2.trans_le (min_le_left _ _)⟩, hy⟩
    · have := (tendsto_rightDeriv_nhdsGT hc hbi).neg
      simpa only [show (-T) = fun y ↦ -T y from rfl, derivWithin_neg_fun, neg_neg] using this

end ScalarMultifractal.Levels.Sets
