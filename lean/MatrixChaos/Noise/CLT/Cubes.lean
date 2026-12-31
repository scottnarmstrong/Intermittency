module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! # Cubes and their inner cubes for the noise CLT

`sections/10-pf-noise.tex:34–37` (Step 2 of the proof of Theorem 4.6). For `r > 0` and an integer
`L ≥ 3`, the half-open cubes `Q n = L r (n + [0,1)^d)` partition `ℝ^d`, and `Q' n` is the closed
cube with the same centre and side `(L - 2) r`. Distinct inner cubes are at distance at least `2 r`,
and `|Q n ∖ Q' n| ≤ (2d/L) |Q n|`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ}

/-- The half-open cube `L r (n + [0,1)^d)`, with `ρ = L r` its side. -/
@[expose] def outerCube (ρ : ℝ) (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' (Set.pi univ fun i => Ico (ρ * n i) (ρ * ((n i : ℝ) + 1)))

/-- The closed cube with the centre of `outerCube (L r) n` and side `(L - 2) r`. -/
@[expose] def innerCube (r L : ℝ) (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' (Set.pi univ fun i => Icc (L * r * n i + r) (L * r * ((n i : ℝ) + 1) - r))

theorem measurableSet_outerCube (ρ : ℝ) (n : Fin d → ℤ) : MeasurableSet (outerCube ρ n) :=
  ((measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_ofLp _).measurable

theorem measurableSet_innerCube (r L : ℝ) (n : Fin d → ℤ) : MeasurableSet (innerCube r L n) :=
  ((measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => measurableSet_Icc)).preimage
    (PiLp.volume_preserving_ofLp _).measurable

theorem innerCube_subset_outerCube {r L : ℝ} (hr : 0 < r) (n : Fin d → ℤ) :
    innerCube r L n ⊆ outerCube (L * r) n := fun x hx i _ =>
  ⟨by linarith [(hx i (mem_univ i)).1], by linarith [(hx i (mem_univ i)).2]⟩

theorem volume_outerCube {ρ : ℝ} (hρ : 0 < ρ) (n : Fin d → ℤ) :
    volume (outerCube ρ n) = ENNReal.ofReal (ρ ^ d) := by
  rw [outerCube, (PiLp.volume_preserving_ofLp _).measure_preimage
    ((measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => measurableSet_Ico)).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [mul_add, mul_one, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hρ.le]

theorem volume_innerCube {r L : ℝ} (hr : 0 < r) (hL : 2 ≤ L) (n : Fin d → ℤ) :
    volume (innerCube r L n) = ENNReal.ofReal (((L - 2) * r) ^ d) := by
  rw [innerCube, (PiLp.volume_preserving_ofLp _).measure_preimage
    ((measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => measurableSet_Icc)).nullMeasurableSet,
    Set.pi_univ_Icc, Real.volume_Icc_pi]
  have : ∀ i : Fin d, ENNReal.ofReal (L * r * ((n i : ℝ) + 1) - r - (L * r * n i + r)) =
      ENNReal.ofReal ((L - 2) * r) := fun i => by congr 1; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg (sub_nonneg.2 hL) hr.le)]

/-- Distinct outer cubes are disjoint. -/
theorem disjoint_outerCube {ρ : ℝ} (hρ : 0 < ρ) {n m : Fin d → ℤ} (h : n ≠ m) :
    Disjoint (outerCube ρ n) (outerCube ρ m) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine Set.disjoint_left.2 fun x hx hy => hi ?_
  have hx' := hx i (mem_univ i)
  have hy' := hy i (mem_univ i)
  simp only [mem_Ico] at hx' hy'
  have h1 : (n i : ℝ) < m i + 1 := by
    by_contra hc
    push Not at hc
    nlinarith [hx'.1, hy'.2]
  have h2 : (m i : ℝ) < n i + 1 := by
    by_contra hc
    push Not at hc
    nlinarith [hx'.2, hy'.1]
  have : n i < m i + 1 := by exact_mod_cast h1
  have : m i < n i + 1 := by exact_mod_cast h2
  omega

/-- Every point lies in the outer cube of its floor index. -/
theorem mem_outerCube_floor {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ outerCube ρ (fun i => ⌊x i / ρ⌋) := fun i _ =>
  ⟨by simpa [mul_comm] using (le_div_iff₀ hρ).1 (Int.floor_le (x i / ρ)),
    by simpa [mul_comm] using (div_lt_iff₀ hρ).1 (Int.lt_floor_add_one (x i / ρ))⟩

/-- Distinct inner cubes are at distance at least `2 r`. -/
theorem two_mul_le_norm_sub_of_innerCube {r L : ℝ} (hr : 0 < r) {n m : Fin d → ℤ}
    (h : n ≠ m) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ innerCube r L n)
    (hy : y ∈ innerCube r L m) (hL : 0 < L) : 2 * r ≤ ‖x - y‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hx' := hx i (mem_univ i)
  have hy' := hy i (mem_univ i)
  simp only [mem_Icc] at hx' hy'
  refine le_trans ?_ (PiLp.norm_apply_le (x - y) i)
  change 2 * r ≤ |x i - y i|
  have hLr : 0 < L * r := mul_pos hL hr
  rcases lt_or_gt_of_ne hi with h' | h'
  · have : (n i : ℝ) + 1 ≤ m i := by exact_mod_cast h'
    have h'' := mul_le_mul_of_nonneg_left this hLr.le
    exact (by linarith only [hx'.2, hy'.1, h''] : 2 * r ≤ -(x i - y i)).trans (neg_le_abs _)
  · have : (m i : ℝ) + 1 ≤ n i := by exact_mod_cast h'
    have h'' := mul_le_mul_of_nonneg_left this hLr.le
    exact (by linarith only [hx'.1, hy'.2, h''] : 2 * r ≤ x i - y i).trans (le_abs_self _)

/-- `|Q ∖ Q'| ≤ (2 d / L) |Q|`. -/
theorem volume_outerCube_diff_innerCube_le {r L : ℝ} (hr : 0 < r) (hL : 2 ≤ L) (n : Fin d → ℤ) :
    (volume (outerCube (L * r) n \ innerCube r L n)).toReal ≤ 2 * d / L * (L * r) ^ d := by
  have hL0 : 0 < L := by linarith
  have hLr : 0 < L * r := mul_pos hL0 hr
  have hfin : volume (innerCube r L n) ≠ ∞ := by
    rw [volume_innerCube hr hL]; exact ENNReal.ofReal_ne_top
  rw [measure_sdiff (innerCube_subset_outerCube hr n)
    (measurableSet_innerCube r L n).nullMeasurableSet hfin,
    ENNReal.toReal_sub_of_le (measure_mono (innerCube_subset_outerCube hr n))
      (by rw [volume_outerCube hLr]; exact ENNReal.ofReal_ne_top),
    volume_outerCube hLr, volume_innerCube hr hL, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by have := sub_nonneg.2 hL; positivity)]
  have h1 : (1 : ℝ) + d * (-(2 / L)) ≤ (1 + -(2 / L)) ^ d :=
    one_add_mul_le_pow (by have : 2 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
                           linarith) d
  have h2 : ((L - 2) * r) ^ d = (1 + -(2 / L)) ^ d * (L * r) ^ d := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [h2]
  have : 0 ≤ (L * r) ^ d := by positivity
  have h3 : 2 * (d : ℝ) / L * (L * r) ^ d = d * (2 / L) * (L * r) ^ d := by ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 this]


/-- The finite box of indices of the outer cubes of side `ρ` which cover the ball of radius `R`. -/
@[expose] noncomputable def cubeIndexBox (d : ℕ) (R ρ : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌈R / ρ⌉) ⌈R / ρ⌉

theorem ball_subset_iUnion_outerCube {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ⋃ a ∈ cubeIndexBox d R ρ, outerCube ρ a := by
  intro x hx
  simp only [mem_iUnion]
  refine ⟨_, ?_, mem_outerCube_floor hρ x⟩
  have hn : ‖x‖ < R := by simpa using hx
  rw [cubeIndexBox, Fintype.mem_piFinset]
  intro i
  have hi : |x i| < R := lt_of_le_of_lt (PiLp.norm_apply_le x i) hn
  have h1 : |x i / ρ| ≤ R / ρ := by
    rw [abs_div, abs_of_pos hρ]; exact div_le_div_of_nonneg_right hi.le hρ.le
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    have := Int.le_ceil (R / ρ)
    push_cast
    linarith [neg_abs_le (x i / ρ)]
  · exact (Int.floor_le_floor (le_trans (le_abs_self _) h1)).trans (Int.floor_le_ceil _)

theorem card_cubeIndexBox_mul_le {ρ : ℝ} (hρ : 0 < ρ) {R : ℝ} (hR : 0 ≤ R) :
    ((cubeIndexBox d R ρ).card : ℝ) * ρ ^ d ≤ (2 * R + 3 * ρ) ^ d := by
  rw [cubeIndexBox, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : (0 : ℝ) ≤ ⌈R / ρ⌉ := by exact_mod_cast Int.ceil_nonneg (div_nonneg hR hρ.le)
  have h2 : (((⌈R / ρ⌉ + 1 - -⌈R / ρ⌉).toNat : ℕ) : ℝ) ≤ 2 * (R / ρ) + 3 := by
    have : (⌈R / ρ⌉ + 1 - -⌈R / ρ⌉).toNat = ((⌈R / ρ⌉ + 1 - -⌈R / ρ⌉ : ℤ) : ℤ).toNat := rfl
    have hnn : 0 ≤ ⌈R / ρ⌉ + 1 - -⌈R / ρ⌉ := by have := Int.ceil_nonneg (div_nonneg hR hρ.le); omega
    have h3 : (((⌈R / ρ⌉ + 1 - -⌈R / ρ⌉).toNat : ℕ) : ℝ) = 2 * (⌈R / ρ⌉ : ℝ) + 1 := by
      have := Int.toNat_of_nonneg hnn
      have h4 : (((⌈R / ρ⌉ + 1 - -⌈R / ρ⌉).toNat : ℕ) : ℤ) = ⌈R / ρ⌉ + 1 - -⌈R / ρ⌉ := this
      have h5 := congrArg (fun z : ℤ => (z : ℝ)) h4
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_one] at h5
      rw [h5]; ring
    rw [h3]
    have := Int.ceil_lt_add_one (R / ρ)
    linarith
  rw [Nat.cast_pow]
  calc ((⌈R / ρ⌉ + 1 - -⌈R / ρ⌉).toNat : ℝ) ^ d * ρ ^ d = (((⌈R / ρ⌉ + 1 - -⌈R / ρ⌉).toNat : ℝ) * ρ) ^ d :=
        (mul_pow _ _ _).symm
    _ ≤ (2 * R + 3 * ρ) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        calc _ ≤ (2 * (R / ρ) + 3) * ρ := mul_le_mul_of_nonneg_right h2 hρ.le
          _ = 2 * R + 3 * ρ := by field_simp


theorem volume_boundary_le {r L : ℝ} (hr : 0 < r) (hL : 2 ≤ L) (T : Finset (Fin d → ℤ)) :
    (volume (⋃ a ∈ T, (outerCube (L * r) a \ innerCube r L a))).toReal ≤
      T.card * (2 * d / L * (L * r) ^ d) := by
  have h := measureReal_biUnion_finset_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) T
    (fun a => outerCube (L * r) a \ innerCube r L a)
  refine h.trans ?_
  calc _ ≤ ∑ a ∈ T, 2 * (d : ℝ) / L * (L * r) ^ d :=
        Finset.sum_le_sum fun a _ => volume_outerCube_diff_innerCube_le hr hL a
    _ = _ := by simp

end MatrixChaos.Noise
