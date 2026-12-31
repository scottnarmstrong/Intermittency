module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.One.Pair.Partition

/-! # The weights of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:532-541`. A point is near the faces of the scale `b t` if its ball of radius `ρ` is
not in its cell of this scale. The source uses the ramp `φ_t` around the faces; here the neighbourhoods are nested:
the radius for the super-block `t` in the weight of index `m` is `3^{l_{t+1}+D+6} + θ_m`, where `θ_m` decreases in
`m`. A point near a point of the neighbourhood of index `m` lies in the neighbourhood of a smaller index. The domains
are nested in the same way. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The ball of radius `ρ` of `x` is not in the cell of scale `s` of `x`. -/
@[expose] def NearFace (s : ℤ) (ρ : ℝ) (x : Vec d) : Prop :=
  ¬ Metric.ball x ρ ⊆ cube (latticePt s (cellOf s x)) s

theorem NearFace.of_norm_sub_le {s : ℤ} {ρ ρ' : ℝ} {x y : Vec d} (hρ : 0 < ρ) (h : ‖x - y‖ ≤ ρ' - ρ)
    (hx : NearFace s ρ x) : NearFace s ρ' y := fun hy ↦ hx <| by
  have h1 : Metric.ball x ρ ⊆ Metric.ball y ρ' := Metric.ball_subset_ball' (by rw [dist_eq_norm]; linarith)
  have h2 : cellOf s x = cellOf s y := cellOf_eq_of_mem (hy (h1 (Metric.mem_ball_self hρ)))
  rw [h2]
  exact h1.trans hy

theorem measurableSet_nearFace (s : ℤ) (ρ : ℝ) : MeasurableSet {x : Vec d | NearFace s ρ x} := by
  have h : {x : Vec d | NearFace s ρ x} = ⋃ z : Fin d → ℤ, Pair.halfCell s z ∩
      ⋃ y ∈ (cube (latticePt s z) s)ᶜ, Metric.ball y ρ := by
    ext x
    simp only [NearFace, Set.not_subset, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Pair.halfCell, exists_prop]
    constructor
    · rintro ⟨y, hy, hy'⟩
      exact ⟨_, rfl, y, hy', Metric.mem_ball_comm.1 hy⟩
    · rintro ⟨z, rfl, y, hy', hy⟩
      exact ⟨y, Metric.mem_ball_comm.1 hy, hy'⟩
  rw [h]
  exact .iUnion fun z ↦ (Pair.measurableSet_halfCell s z).inter
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet

/-- The margin `θ_m = 2 · 3^{l_m + D + 3}`. -/
@[expose] noncomputable def rampMargin (l : ℕ → ℤ) (D : ℕ) (m : ℕ) : ℝ := 2 * (3 : ℝ) ^ (l m + D + 3)

/-- The radius of the super-block `t` in the weight of index `m`. -/
@[expose] noncomputable def rampRadius (l : ℕ → ℤ) (D t m : ℕ) : ℝ :=
  (3 : ℝ) ^ (l (t + 1) + D + 6) + rampMargin l D m

/-- The neighbourhood of the faces of the super-block `t` in the weight of index `m`. -/
@[expose] def rampSet (b l : ℕ → ℤ) (D t m : ℕ) : Set (Vec d) := {x | NearFace (b t) (rampRadius l D t m) x}

/-- The product over the super-blocks `t < n` with the radii of index `m`. -/
@[expose] noncomputable def rampProd (a : ℝ≥0∞) (b l : ℕ → ℤ) (D n m : ℕ) (x : Vec d) : ℝ≥0∞ :=
  ∏ t ∈ Finset.range n, (1 + a * (rampSet b l D t m).indicator 1 x)

/-- The domains `𝒪_m`, with `𝒪_0 = D`. -/
@[expose] noncomputable def rampDomain (l : ℕ → ℤ) (D : ℕ) : ℕ → Set (Vec d)
  | 0 => cube 0 0
  | m + 1 => Metric.ball 0 (1 / 18 + rampMargin l D (m + 1))

/-- The weight of index `m`. -/
@[expose] noncomputable def rampWeight (a : ℝ≥0∞) (b l : ℕ → ℤ) (D m : ℕ) (x : Vec d) : ℝ≥0∞ :=
  (rampDomain l D m).indicator 1 x * rampProd a b l D m m x

variable {a : ℝ≥0∞} {b l : ℕ → ℤ} {D : ℕ}

theorem rampMargin_pos (l : ℕ → ℤ) (D m : ℕ) : 0 < rampMargin l D m := by
  unfold rampMargin; positivity

theorem rampRadius_pos (l : ℕ → ℤ) (D t m : ℕ) : 0 < rampRadius l D t m :=
  add_pos (by positivity) (rampMargin_pos l D m)

theorem rampMargin_antitone (hl : Antitone l) : Antitone (rampMargin l D) := fun m n h ↦ by
  have := hl h
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by lia)) two_pos.le

theorem measurableSet_rampSet (b l : ℕ → ℤ) (D t m : ℕ) : MeasurableSet (rampSet (d := d) b l D t m) :=
  measurableSet_nearFace _ _

theorem measurable_rampProd (a : ℝ≥0∞) (b l : ℕ → ℤ) (D n m : ℕ) :
    Measurable (rampProd (d := d) a b l D n m) :=
  Finset.measurable_fun_prod _ fun t _ ↦
    ((measurable_one.indicator (measurableSet_rampSet b l D t m)).const_mul a).const_add 1

theorem measurableSet_rampDomain (l : ℕ → ℤ) (D m : ℕ) : MeasurableSet (rampDomain (d := d) l D m) := by
  cases m
  · exact measurableSet_cube 0 0
  · exact Metric.isOpen_ball.measurableSet

theorem measurable_rampWeight (a : ℝ≥0∞) (b l : ℕ → ℤ) (D m : ℕ) : Measurable (rampWeight (d := d) a b l D m) :=
  (measurable_one.indicator (measurableSet_rampDomain l D m)).mul (measurable_rampProd a b l D m m)

theorem rampProd_le_pow (n m : ℕ) (x : Vec d) : rampProd a b l D n m x ≤ (1 + a) ^ n := by
  refine (Finset.prod_le_pow_card _ _ _ fun t _ ↦ ?_).trans_eq (by rw [Finset.card_range])
  exact add_le_add_right (mul_le_of_le_one_right zero_le (Set.indicator_le (fun _ _ ↦ le_rfl) x)) _

theorem rampWeight_le_pow (m : ℕ) (x : Vec d) : rampWeight a b l D m x ≤ (1 + a) ^ m :=
  (mul_le_of_le_one_left zero_le (Set.indicator_le (fun _ _ ↦ le_rfl) x)).trans (rampProd_le_pow m m x)

/-- A close point has the factors of a larger margin. -/
theorem rampProd_le_of_norm_sub_le (n : ℕ) {m k : ℕ} {x y : Vec d}
    (h : ‖x - y‖ ≤ rampMargin l D k - rampMargin l D m) : rampProd a b l D n m x ≤ rampProd a b l D n k y := by
  refine Finset.prod_le_prod fun t _ ↦ add_le_add_right (mul_le_mul_right ?_ _) _
  by_cases hx : x ∈ rampSet b l D t m
  · have hy : y ∈ rampSet b l D t k :=
      NearFace.of_norm_sub_le (rampRadius_pos l D t m) (by unfold rampRadius; linarith) hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- **The new super-block.** -/
theorem rampWeight_succ_le (n : ℕ) (x : Vec d) :
    rampWeight a b l D (n + 1) x = (rampDomain l D (n + 1)).indicator 1 x * rampProd a b l D n (n + 1) x *
      (1 + a * (rampSet b l D n (n + 1)).indicator 1 x) := by
  rw [rampWeight, rampProd, Finset.prod_range_succ, ← mul_assoc, rampProd]

/-- **The comparison** of the weight at `x` with the weight of a smaller index at a close point. -/
theorem rampWeight_compare {n k : ℕ} (hkn : k ≤ n) {x y : Vec d}
    (h : ‖x - y‖ ≤ rampMargin l D k - rampMargin l D (n + 1)) (hy : y ∈ cube 0 0) :
    (rampDomain l D (n + 1)).indicator 1 x * rampProd a b l D n (n + 1) x ≤
      (1 + a) ^ (n - k) * rampWeight a b l D k y := by
  by_cases hx : x ∈ rampDomain l D (n + 1)
  · have hyk : y ∈ rampDomain l D k := by
      cases k with
      | zero => exact hy
      | succ k =>
        have hx' : ‖x‖ < 1 / 18 + rampMargin l D (n + 1) := mem_ball_zero_iff.1 hx
        refine mem_ball_zero_iff.2 ?_
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
    rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, rampWeight, Set.indicator_of_mem hyk, Pi.one_apply, one_mul]
    have h1 : rampProd a b l D n (n + 1) x ≤ (1 + a) ^ (n - k) * rampProd a b l D k (n + 1) x := by
      rw [rampProd, rampProd, ← Finset.prod_range_mul_prod_Ico _ hkn, mul_comm]
      refine mul_le_mul_left ((Finset.prod_le_pow_card _ _ _ fun t _ ↦ ?_).trans_eq (by rw [Nat.card_Ico])) _
      exact add_le_add_right (mul_le_of_le_one_right zero_le (Set.indicator_le (fun _ _ ↦ le_rfl) x)) _
    exact h1.trans (mul_le_mul_right (rampProd_le_of_norm_sub_le k h) _)
  · rw [Set.indicator_of_notMem hx, zero_mul]
    exact zero_le

/-- The weights decrease apart from the new factor. -/
theorem rampWeight_succ_le_add (hl : Antitone l) (n : ℕ) {x : Vec d} (hx : x ∈ cube 0 0) :
    rampWeight a b l D (n + 1) x ≤ rampWeight a b l D n x +
      a * ((rampDomain l D (n + 1)).indicator 1 x * rampProd a b l D n (n + 1) x *
        (rampSet b l D n (n + 1)).indicator 1 x) := by
  have h := rampWeight_compare (a := a) (b := b) (l := l) (D := D) (le_refl n) (x := x) (y := x)
    (by rw [sub_self, norm_zero]; exact sub_nonneg.2 (rampMargin_antitone hl n.le_succ)) hx
  rw [Nat.sub_self, pow_zero, one_mul] at h
  rw [rampWeight_succ_le, mul_add, mul_one]
  exact add_le_add h (by rw [mul_left_comm])

/-- The step of the margins: the cubes of the rungs are smaller than the differences of the margins. -/
theorem le_rampMargin_sub {n k : ℕ} {N : ℤ} (hl : ∀ m, l (m + 1) = l m - N) (hN : 1 ≤ N) (hkn : k ≤ n) {i : ℤ}
    (hi : i ≤ l k + D + 2) : 3 * (3 : ℝ) ^ i ≤ rampMargin l D k - rampMargin l D (n + 1) := by
  have h0 : Antitone l := antitone_nat_of_succ_le fun m ↦ by rw [hl]; linarith
  have h1 : rampMargin l D (n + 1) ≤ rampMargin l D (k + 1) := rampMargin_antitone h0 (by lia)
  have h2 : rampMargin l D (k + 1) ≤ 2 * (3 : ℝ) ^ (l k + D + 2) :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by rw [hl]; lia)) two_pos.le
  have h3 : rampMargin l D k = 6 * (3 : ℝ) ^ (l k + D + 2) := by
    rw [rampMargin, show l k + D + 3 = l k + D + 2 + 1 by ring, zpow_add_one₀ three_ne_zero]; ring
  have h4 : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (l k + D + 2) := zpow_le_zpow_right₀ (by norm_num) hi
  have h5 : (0 : ℝ) < (3 : ℝ) ^ (l k + D + 2) := by positivity
  rw [h3]; linarith

end ScalarMultifractal.One.Diff.Limit
