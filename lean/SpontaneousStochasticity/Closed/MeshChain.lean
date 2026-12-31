module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chaining adjacent dyadic mesh increments

For each point of the unit interval, the left mesh endpoints converge
to the point, moving by at most one edge on passing to the next mesh.
-/

public section

namespace SpontaneousStochasticity.Closed

open Filter Set
open scoped ENNReal Topology

private theorem closed_meshFloor_succ {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    let i := ⌊(2 : ℝ) ^ r * x⌋₊
    let j := ⌊(2 : ℝ) ^ (r + 1) * x⌋₊
    j = 2 * i ∨ j = 2 * i + 1 := by
  intro i j
  have hr : 0 ≤ (2 : ℝ) ^ r * x := by positivity
  have hs : 0 ≤ (2 : ℝ) ^ (r + 1) * x := by positivity
  have hi : (i : ℝ) ≤ (2 : ℝ) ^ r * x := Nat.floor_le hr
  have hi' : (2 : ℝ) ^ r * x < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : (j : ℝ) ≤ (2 : ℝ) ^ (r + 1) * x := Nat.floor_le hs
  have hj' : (2 : ℝ) ^ (r + 1) * x < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [pow_succ, mul_right_comm] at hj hj'
  have hjlo : (2 * i : ℕ) ≤ j := by
    by_contra! h
    have hc : ((j + 1 : ℕ) : ℝ) ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    linarith only [hi, hj', hc]
  have hjhi : j < (2 * i : ℕ) + 2 := by
    by_contra! h
    have hc : (((2 * i + 2 : ℕ)) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    push_cast at hc
    linarith only [hi', hj, hc]
  omega

private theorem closed_meshFloor_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun r : ℕ => (⌊(2 : ℝ) ^ r * x⌋₊ : ℝ) / (2 : ℝ) ^ r) atTop (𝓝 x) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have he (r : ℕ) :
      dist ((⌊(2 : ℝ) ^ r * x⌋₊ : ℝ) / (2 : ℝ) ^ r) x ≤ ((2 : ℝ)⁻¹) ^ r := by
    have hr : 0 < (2 : ℝ) ^ r := by positivity
    have h₁ := Nat.floor_le (mul_nonneg hr.le hx)
    have h₂ := Nat.lt_floor_add_one ((2 : ℝ) ^ r * x)
    have hle : (⌊(2 : ℝ) ^ r * x⌋₊ : ℝ) / (2 : ℝ) ^ r ≤ x := by
      exact (div_le_iff₀ hr).2 (by simpa only [mul_comm x] using h₁)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), inv_pow, neg_sub, ← one_div]
    apply (le_div_iff₀ hr).2
    have hh : (x - (⌊(2 : ℝ) ^ r * x⌋₊ : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ r =
        x * (2 : ℝ) ^ r - (⌊(2 : ℝ) ^ r * x⌋₊ : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ hr.ne']
    rw [hh, mul_comm x]
    linarith only [h₂]
  refine Metric.tendsto_nhds.2 fun ε hε =>
    (Metric.tendsto_nhds.1 ht ε hε).mono fun r hr => (he r).trans_lt ?_
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ r by positivity)] using hr

/-- Chaining all adjacent mesh bounds controls the diameter of the image
of the interval. The parameter is normalized to the unit interval. -/
theorem closed_mesh_chain {X : Type*} [EMetricSpace X]
    (U : ℝ → X) (hU : ContinuousOn U (Icc 0 1)) (D : ℕ → ℝ≥0∞)
    (hD : ∀ r (i : ℕ), i < 2 ^ r →
      edist (U ((i : ℝ) / (2 : ℝ) ^ r)) (U (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)) ≤ D r)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    edist (U x) (U y) ≤ 2 * ∑' r, D r := by
  have hbase (x : ℝ) (hx : x ∈ Icc 0 1) :
      edist (U 0) (U x) ≤ ∑' r, D r := by
    let i (r : ℕ) := ⌊(2 : ℝ) ^ r * x⌋₊
    let t (r : ℕ) := (i r : ℝ) / (2 : ℝ) ^ r
    have hi (r : ℕ) : i r ≤ 2 ^ r := by
      have hh := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ r * x from mul_nonneg (by positivity) hx.1)
      have hh' : (i r : ℝ) ≤ (2 : ℝ) ^ r := hh.trans (mul_le_of_le_one_right (by positivity) hx.2)
      exact_mod_cast hh'
    have hmem (r : ℕ) : t r ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [t]; positivity, (div_le_one (by positivity : 0 < (2 : ℝ) ^ r)).2
        (by exact_mod_cast hi r)⟩
    have hlim : Tendsto (U ∘ t) atTop (𝓝 (U x)) := by
      apply (hU x hx).tendsto.comp
      exact tendsto_nhdsWithin_iff.2 ⟨closed_meshFloor_tendsto hx.1, Eventually.of_forall hmem⟩
    let V : ℕ → X
      | 0 => U 0
      | r + 1 => U (t r)
    have hV : Tendsto V atTop (𝓝 (U x)) :=
      (tendsto_add_atTop_iff_nat 1).1 hlim
    have hstep (r : ℕ) : edist (V r) (V (r + 1)) ≤ D r := by
      cases r with
      | zero =>
        have hi0 : i 0 = 0 ∨ i 0 = 1 := by have := hi 0; simp only [pow_zero] at this; omega
        rcases hi0 with h | h
        · simp only [V, t, h, Nat.cast_zero, zero_div, edist_self, zero_le]
        · simpa only [V, t, h, pow_zero, div_one, Nat.cast_zero, Nat.cast_one, zero_add] using
            hD 0 0 (by norm_num)
      | succ r =>
        rcases closed_meshFloor_succ hx.1 r with hr | hr
        · have he : t (r + 1) = t r := by
            dsimp only [t]
            change i (r + 1) = 2 * i r at hr
            rw [hr, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
            ring
          change edist (U (t r)) (U (t (r + 1))) ≤ _
          rw [he, edist_self]
          exact zero_le
        · change i (r + 1) = 2 * i r + 1 at hr
          have hlt : 2 * i r < 2 ^ (r + 1) := by
            have hh := hi (r + 1)
            omega
          have he : ((2 * i r : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) = t r := by
            dsimp only [t]
            push_cast
            rw [pow_succ]
            ring
          change edist (U (t r)) (U (t (r + 1))) ≤ _
          rw [← he]
          rw [show t (r + 1) = ((2 * i r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) by
            dsimp only [t]; rw [hr]]
          exact hD (r + 1) (2 * i r) hlt
    exact edist_le_tsum_of_edist_le_of_tendsto₀ D hstep hV
  rw [two_mul]
  exact (edist_triangle (U x) (U 0) (U y)).trans
    (add_le_add (edist_comm (U x) (U 0) ▸ hbase x hx) (hbase y hy))

end SpontaneousStochasticity.Closed
