module

public import AZCondensed.Frozen.Defs.maximalAverage
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Analysis.Normed.Lp.PiLp

/-! Locality of the scalar observation for a continuous representative and a weak gradient. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

variable {d : ℕ}

theorem observation_cube_subset {n c : ℤ} (hc : n + 2 ≤ c) {y z : Vec d}
    (hy : y ∈ cube z (c - 2)) : cube y (n + 1) ⊆ cube z c := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hx hy ⊢
  intro i
  have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show n ≤ c - 2 by omega)
  have he : (3 : ℝ) ^ c = 9 * (3 : ℝ) ^ (c - 2) := by
    rw [show c = (c - 2) + 2 by omega, zpow_add₀ (by norm_num)]
    norm_num
    exact mul_comm _ _
  have hstep : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num), mul_comm]
  rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
  have hp0 : 0 < (3 : ℝ) ^ (c - 2) := by positivity
  exact (abs_add_le _ _).trans_lt (by linarith only [hx i, hy i, hp, he, hstep, hp0])

theorem observation_offset_mem {n : ℤ} {y e' : Vec d}
    (he' : Book.Ch02.vecNorm e' = 1)
    (rv : {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧
        rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧ rv.2 ∈ cube 0 0}) :
    y + (3 : ℝ) ^ n • rv.val.2 ∈ cube y (n + 1) ∧
      y + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' ∈ cube y (n + 1) := by
  have hr : 0 < rv.val.1 := (by positivity : 0 < (3 : ℝ) ^ (n - 2)).trans rv.property.1
  have h3 : 0 < (3 : ℝ) ^ n := by positivity
  have hprev : (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ n / 3 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have hnext : (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0) n
  constructor <;> rw [Prelim.mem_cube_iff_coord] <;> intro i
  all_goals
    have hi := Prelim.mem_cube_iff_coord.1 rv.property.2.2 i
    simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hi
    have hυ : |(3 : ℝ) ^ n * rv.val.2 i| ≤ (3 : ℝ) ^ n / 2 := by
      rw [abs_mul, abs_of_pos h3]
      linarith only [mul_le_mul_of_nonneg_left hi.le h3.le]
    have hei : |e' i| ≤ 1 :=
      (PiLp.norm_apply_le (WithLp.toLp 2 e' : EuclideanSpace ℝ (Fin d)) i).trans he'.le
    have hinc : |rv.val.1 * e' i| ≤ (3 : ℝ) ^ n / 3 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le hei).trans (rv.property.2.1.trans_eq hprev)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hnext]
    first
    | rw [add_sub_cancel_left]; linarith only [hυ, h3]
    | rw [show y i + (3 : ℝ) ^ n * rv.val.2 i + rv.val.1 * e' i - y i =
          (3 : ℝ) ^ n * rv.val.2 i + rv.val.1 * e' i by ring]
      linarith only [abs_add_le ((3 : ℝ) ^ n * rv.val.2 i) (rv.val.1 * e' i), hυ, hinc, h3]

/-- The observation evaluates the interior representative and depends on the gradient only through
its a.e. class on the larger cube. -/
theorem observationValue_eq_of_representatives {n c : ℤ} (hc : n + 2 ≤ c)
    {z y e' : Vec d} (hy : y ∈ cube z (c - 2)) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) {f v : Vec d → ℝ} {G H : Vec d → Vec d}
    (hv : ContinuousOn v (cube z c)) (hf : v =ᵐ[volume.restrict (cube z c)] f)
    (hG : G =ᵐ[volume.restrict (cube z c)] H) :
    observationValue n e' obs y (shrinkingAverageLimit f) G =
      observationValue n e' obs y v H := by
  have hsub := observation_cube_subset hc hy
  cases obs with
  | none =>
    have hsub' : cube y n ⊆ cube y (n + 1) := by
      rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    simp only [observationValue]
    congr 1
    funext j
    unfold volumeAverageVec volumeAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub'.trans hsub) hG] with x hx
    rw [hx]
  | some rv =>
    have heq : Set.EqOn (shrinkingAverageLimit f) v (cube z c) := by
      intro x hx
      obtain ⟨r, hr, hball⟩ :=
        Metric.isOpen_iff.1 (Model.cube_isDomain z c).1 x hx
      have hb : euclideanBall x r ⊆ cube z c := fun x hx ↦ hball (euclideanBall_subset_metricBall hr hx)
      exact shrinkingAverageLimit_eq_of_local hr (hv.mono hb)
        (ae_restrict_of_ae_restrict_of_subset hb hf)
    obtain ⟨h₁, h₂⟩ := observation_offset_mem (y := y) he' rv
    simp only [observationValue, heq (hsub h₁), heq (hsub h₂)]

theorem observation_latticeAverage_nonneg {z : Vec d} {n c : ℤ} {F : Vec d → ℝ}
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ latticeAverage z n c F := by
  unfold latticeAverage
  exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ hF _) (Nat.cast_nonneg _)

end AZCondensed.Slopes
