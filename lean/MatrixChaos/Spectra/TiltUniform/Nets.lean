module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! Internal polynomial-size nets for the simultaneous-tilt argument (`12-spectra.tex:159, 163`). -/

public section

open Set

namespace MatrixChaos.Spectra

/-- Bounded sets of tilt coordinates have internal nets of cardinality (O((1+t)^d))
at radius (1/t) in the sup norm. Each occupied mesh cell supplies one representative. -/
theorem exists_tiltNet_card_le {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Bornology.IsBounded K) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
      ∃ T : Finset (Fin d → ℝ), (↑T : Set (Fin d → ℝ)) ⊆ K ∧
        (T.card : ℝ) ≤ C * (1 + t) ^ d ∧
        ∀ x ∈ K, ∃ y ∈ T, dist x y ≤ 1 / t := by
  classical
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : Fin d → ℝ)
  let M := max R 1
  have hM : 1 ≤ M := le_max_right _ _
  have hxM (x : Fin d → ℝ) (hx : x ∈ K) (i : Fin d) : |x i| ≤ M := by
    have H := hR hx
    rw [Metric.mem_closedBall] at H
    have hi := (dist_pi_le_iff (show 0 ≤ R from dist_nonneg.trans H)).mp H i
    exact (by simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using hi : |x i| ≤ R) |>.trans (le_max_left _ _)
  refine ⟨(2 * M + 2) ^ d, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let idx (x : Fin d → ℝ) (i : Fin d) : ℤ := ⌊x i * t⌋
  let J := Finset.Icc ⌊-M * t⌋ ⌊M * t⌋
  let D := Fintype.piFinset fun _ : Fin d => J
  let E := D.filter fun i => ∃ x ∈ K, idx x = i
  have hex (i : E) : ∃ x ∈ K, idx x = i.val := (Finset.mem_filter.mp i.property).2
  let rep (i : E) := (hex i).choose
  let T := E.attach.image rep
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hex i).choose_spec.1
  · have hJ : (J.card : ℝ) ≤ (2 * M + 2) * (1 + t) := by
      have ha : ⌊-M * t⌋ ≤ ⌊M * t⌋ + 1 := by
        have h := Int.floor_le_floor (show -M * t ≤ M * t by nlinarith [mul_nonneg (zero_le_one.trans hM) ht0.le])
        omega
      have h := Int.card_Icc_of_le _ _ ha
      change ((J.card : ℕ) : ℤ) = ⌊M * t⌋ + 1 - ⌊-M * t⌋ at h
      have h' := congrArg (Int.cast : ℤ → ℝ) h
      push_cast at h'
      nlinarith only [h', Int.floor_le (M * t), Int.lt_floor_add_one (-M * t), hM, ht]
    calc
      (T.card : ℝ) ≤ (E.card : ℝ) := by
        exact_mod_cast Finset.card_image_le.trans_eq Finset.card_attach
      _ ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = (J.card : ℝ) ^ d := by
        simp only [D, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow]
      _ ≤ ((2 * M + 2) * (1 + t)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ d
      _ = _ := mul_pow _ _ _
  · intro x hx
    have hidx : idx x ∈ D := by
      rw [Fintype.mem_piFinset]
      intro i
      refine Finset.mem_Icc.mpr ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩
      · exact mul_le_mul_of_nonneg_right (abs_le.mp (hxM x hx i)).1 ht0.le
      · exact mul_le_mul_of_nonneg_right (abs_le.mp (hxM x hx i)).2 ht0.le
    let i : E := ⟨idx x, Finset.mem_filter.mpr ⟨hidx, x, hx, rfl⟩⟩
    refine ⟨rep i, Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [dist_pi_le_iff (by positivity)]
    intro j
    have hfloor : ⌊rep i j * t⌋ = ⌊x j * t⌋ := congrFun (hex i).choose_spec.2 j
    have hl := Int.floor_le (rep i j * t)
    have hu := Int.lt_floor_add_one (rep i j * t)
    rw [hfloor] at hl hu
    rw [Real.dist_eq, le_div_iff₀ ht0, ← abs_of_pos ht0, ← abs_mul, sub_mul]
    rw [abs_le]
    constructor <;> nlinarith only [Int.floor_le (x j * t), Int.lt_floor_add_one (x j * t), hl, hu]

end MatrixChaos.Spectra
