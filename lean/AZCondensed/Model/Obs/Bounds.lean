module

public import AZCondensed.Model.Obs.Geometry
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Model.Obs.Flux
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Pi

/-! # Boundary and oscillation bounds for observations. -/

public section

open MeasureTheory Homogenization
open scoped ENNReal Pointwise

namespace AZCondensed.Model

/-- The arithmetic mean of the normalized surface integrals on the `2(d+1)` faces of a cube. -/
@[expose] noncomputable def cubeBoundaryAverage {d : ℕ} (y : Vec (d + 1)) (n : ℤ)
    (f : Vec (d + 1) → ℝ) : ℝ :=
  let a := fun i ↦ y i - (3 : ℝ) ^ n / 2
  let b := fun i ↦ y i + (3 : ℝ) ^ n / 2
  (∑ i : Fin (d + 1), ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x)) +
    ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x))) /
    (2 * (d + 1 : ℝ) * ((3 : ℝ) ^ n) ^ d)

theorem closedBox_subset_observationBall {d : ℕ} (y : Vec d) (n : ℤ) :
    Set.Icc (fun i ↦ y i - (3 : ℝ) ^ n / 2) (fun i ↦ y i + (3 : ℝ) ^ n / 2) ⊆
      Metric.ball y (5 / 6 * (3 : ℝ) ^ n) := by
  have hn : (0 : ℝ) < 3 ^ n := by positivity
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith only [hx.1 i, hn], by linarith only [hx.2 i, hn]⟩

theorem observation_face_volume {d : ℕ} (y : Vec (d + 1)) (n : ℤ) (i : Fin (d + 1)) :
    let a := fun j ↦ y j - (3 : ℝ) ^ n / 2
    let b := fun j ↦ y j + (3 : ℝ) ^ n / 2
    (volume (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))).toReal = ((3 : ℝ) ^ n) ^ d := by
  dsimp only
  rw [Real.volume_Icc_pi_toReal (fun j ↦ by
    simp only [Function.comp_apply]
    linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) n])]
  simp only [Function.comp_apply, show ∀ v : ℝ, v + 3 ^ n / 2 - (v - 3 ^ n / 2) = (3 : ℝ) ^ n by intro v; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cube_ae_eq_box {d : ℕ} (y : Vec d) (n : ℤ) :
    cube y n =ᵐ[volume] Set.Icc (fun i ↦ y i - (3 : ℝ) ^ n / 2) (fun i ↦ y i + (3 : ℝ) ^ n / 2) := by
  rw [Prelim.cube_eq_axisCube, axisCube]
  simp_rw [show ∀ a : ℝ, a - (3 : ℝ) ^ n / 2 + 3 ^ n = a + 3 ^ n / 2 by intro a; ring]
  exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))

/-- The weak gradient mean is the difference of the two opposite face integrals, divided by the cube volume. -/
theorem cubeAverage_grad_eq_faces {d : ℕ} (y : Vec (d + 1)) (n : ℤ) {U : Set (Vec (d + 1))}
    (u : H1Function U) (hu : ContinuousOn u.toFun U)
    (hK : Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ⊆ U) (i : Fin (d + 1)) :
    let a := fun j ↦ y j - (3 : ℝ) ^ n / 2
    let b := fun j ↦ y j + (3 : ℝ) ^ n / 2
    volumeAverageVec (cube y n) u.grad i = ((3 : ℝ) ^ n) ^ (-(Int.ofNat (d + 1))) *
      ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u.toFun (i.insertNth (b i) x)) -
        ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u.toFun (i.insertNth (a i) x)) := by
  intro a b
  let V := Metric.ball y (5 / 6 * (3 : ℝ) ^ n)
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  have hV : IsOpenBoundedConvexDomain V := isOpenBoundedConvexDomain_ball y (by positivity)
  have hVU : V ⊆ U := Metric.ball_subset_closedBall.trans hK
  let w := u.restrict hV.isOpen hVU
  have hcont : ContinuousOn w.toFun (closure V) := by
    rw [show closure V = Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) from closure_ball _ (by positivity)]
    exact hu.mono hK
  have hball : Metric.closedBall y ((3 : ℝ) ^ n / 2) ⊆ V :=
    Metric.closedBall_subset_ball (by linarith only [hp])
  have hbox : Set.Icc a b ⊆ V := closedBox_subset_observationBall y n
  have hab : a ≤ b := fun j ↦ by dsimp [a, b]; linarith only [hp]
  have h := integral_grad_box_eq_faces hV w hcont (by positivity) hball a b hab hbox i
  change (∫ x in Set.Icc a b, u.grad x i) = _ at h
  rw [volumeAverageVec, volumeAverage, Prelim.volume_cube_toReal, setIntegral_congr_set (cube_ae_eq_box y n), h]
  rw [zpow_neg, show Int.ofNat (d + 1) = ((d + 1 : ℕ) : ℤ) from rfl, zpow_natCast]
  rfl

private theorem abs_mean_grad_le_boundary {d : ℕ} (y : Vec (d + 1)) (n : ℤ)
    {U : Set (Vec (d + 1))} (u : H1Function U) (hu : ContinuousOn u.toFun U)
    (hK : Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ⊆ U) (e' : Vec (d + 1))
    (he : Book.Ch02.vecNorm e' = 1) (c : ℝ) :
    |vecDot e' (volumeAverageVec (cube y n) u.grad)| ≤
      2 * (d + 1 : ℝ) * (3 : ℝ) ^ (-n) * cubeBoundaryAverage y n (fun x ↦ |u.toFun x - c|) := by
  classical
  let a := fun j : Fin (d + 1) ↦ y j - (3 : ℝ) ^ n / 2
  let b := fun j : Fin (d + 1) ↦ y j + (3 : ℝ) ^ n / 2
  let S (i : Fin (d + 1)) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  have hab : a ≤ b := fun j ↦ by dsimp [a, b]; linarith only [hp]
  have hbox : Set.Icc a b ⊆ U := (closedBox_subset_observationBall y n).trans (Metric.ball_subset_closedBall.trans hK)
  have hface (i : Fin (d + 1)) (t : ℝ) (ht : t ∈ Set.Icc (a i) (b i)) :
      IntegrableOn (fun x : Vec d ↦ u.toFun (i.insertNth t x)) (S i) :=
    (hu.comp (observation_continuous_insertNth_real i t).continuousOn
      ((observation_face_mapsTo_box a b i ht).mono_right hbox)).integrableOn_compact isCompact_Icc
  have hconst (i : Fin (d + 1)) : IntegrableOn (fun _ : Vec d ↦ c) (S i) :=
    integrableOn_const (isCompact_Icc.measure_lt_top).ne
  have hcoord (i : Fin (d + 1)) : |e' i| ≤ 1 := by
    have h := sq_apply_le_vecNormSq e' i
    rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he, one_pow] at h
    exact abs_le.2 ⟨by nlinarith only [h], by nlinarith only [h]⟩
  have hterm (i : Fin (d + 1)) :
      |volumeAverageVec (cube y n) u.grad i| ≤ ((3 : ℝ) ^ n) ^ (-(Int.ofNat (d + 1))) *
        ((∫ x in S i, |u.toFun (i.insertNth (a i) x) - c|) +
          ∫ x in S i, |u.toFun (i.insertNth (b i) x) - c|) := by
    rw [cubeAverage_grad_eq_faces y n u hu hK i, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq : (∫ x in S i, u.toFun (i.insertNth (b i) x)) -
        (∫ x in S i, u.toFun (i.insertNth (a i) x)) =
        (∫ x in S i, u.toFun (i.insertNth (b i) x) - c) -
          (∫ x in S i, u.toFun (i.insertNth (a i) x) - c) := by
      rw [integral_sub (hface i _ ⟨hab i, le_rfl⟩) (hconst i),
        integral_sub (hface i _ ⟨le_rfl, hab i⟩) (hconst i)]
      ring
    change |(∫ x in S i, u.toFun (i.insertNth (b i) x)) - (∫ x in S i, u.toFun (i.insertNth (a i) x))| ≤ _
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [add_comm]
    have hnorm (t : ℝ) := norm_integral_le_integral_norm
      (fun x : Vec d ↦ u.toFun (i.insertNth t x) - c) (μ := volume.restrict (S i))
    simpa only [Real.norm_eq_abs] using add_le_add (hnorm (a i)) (hnorm (b i))
  calc
    |vecDot e' (volumeAverageVec (cube y n) u.grad)| ≤
        ∑ i, |e' i * volumeAverageVec (cube y n) u.grad i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((3 : ℝ) ^ n) ^ (-(Int.ofNat (d + 1))) *
        ((∫ x in S i, |u.toFun (i.insertNth (a i) x) - c|) +
          ∫ x in S i, |u.toFun (i.insertNth (b i) x) - c|) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hcoord i)).trans (hterm i)
    _ = _ := by
      rw [← Finset.mul_sum, cubeBoundaryAverage, zpow_neg,
        show Int.ofNat (d + 1) = ((d + 1 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_neg, pow_succ]
      set B : ℝ := ∑ i : Fin (d + 1), ((∫ x in S i, |u.toFun (i.insertNth (a i) x) - c|) +
        ∫ x in S i, |u.toFun (i.insertNth (b i) x) - c|)
      change _ * B = _ * (B / _)
      field_simp

/-- Lemma 3.5 (boundary pairing). The cell and increment observations are bounded by normalized face and
two-point values. -/
theorem observation_boundary_pairing (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℤ) (z y e' υ : Vec (d + 1)) (r : ℝ),
      n + 2 ≤ m →
      (∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin (d + 1) → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) → υ ∈ cube 0 0 →
      ∀ (u : H1Function (cube z m)) (_hu : ContinuousOn u.toFun (cube z m)) (c : ℝ),
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)|
        (|u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - u.toFun (y + (3 : ℝ) ^ n • υ)| / r) ≤
        C * (3 : ℝ) ^ (-n) * (cubeBoundaryAverage y n (fun x ↦ |u.toFun x - c|) +
          |u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - c| + |u.toFun (y + (3 : ℝ) ^ n • υ) - c|) := by
  refine ⟨2 * (d + 1 : ℝ) + 9, by positivity, ?_⟩
  intro n m z y e' υ r hm hz hy hyz he hr hr' hυ u hu c
  have hgeo := observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ
  have hsub : cube z (m - 1) ⊆ cube z m := by
    rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hb : 0 ≤ cubeBoundaryAverage y n (fun x ↦ |u.toFun x - c|) := by
    unfold cubeBoundaryAverage
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)) (by positivity)
  have hp : (0 : ℝ) < (3 : ℝ) ^ (-n) := by positivity
  have hr0 : 0 < r := (zpow_pos (by norm_num) _).trans hr
  have hri : r⁻¹ ≤ 9 * (3 : ℝ) ^ (-n) := by
    refine (inv_le_inv₀ hr0 (zpow_pos (by norm_num : (0 : ℝ) < 3) (n - 2))).2 ?_ |>.trans_eq ?_
    · exact hr.le
    · rw [← zpow_neg, show -(n - 2) = -n + 2 by omega, zpow_add₀ (by norm_num)]
      norm_num [mul_comm]
  apply max_le
  · refine (abs_mean_grad_le_boundary y n u hu (hgeo.1.trans hsub) e' he c).trans ?_
    have hc : 2 * (d + 1 : ℝ) ≤ 2 * (d + 1 : ℝ) + 9 := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc hp.le)
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _)))
      hb (by positivity)
  · rw [div_eq_mul_inv]
    have ht := abs_sub (u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - c)
      (u.toFun (y + (3 : ℝ) ^ n • υ) - c)
    rw [sub_sub_sub_cancel_right] at ht
    calc
      _ ≤ (|u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - c| +
          |u.toFun (y + (3 : ℝ) ^ n • υ) - c|) * (9 * (3 : ℝ) ^ (-n)) :=
        mul_le_mul ht hri (inv_nonneg.2 hr0.le) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        gcongr <;> linarith only [hb, abs_nonneg (u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - c),
          abs_nonneg (u.toFun (y + (3 : ℝ) ^ n • υ) - c), Nat.cast_nonneg (α := ℝ) d]

private theorem cubeBoundaryAverage_le_of_bound {d : ℕ} (y : Vec (d + 1)) (n : ℤ)
    (f : Vec (d + 1) → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ x ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n), |f x| ≤ B) :
    cubeBoundaryAverage y n f ≤ B := by
  let a := fun j : Fin (d + 1) ↦ y j - (3 : ℝ) ^ n / 2
  let b := fun j : Fin (d + 1) ↦ y j + (3 : ℝ) ^ n / 2
  let S (i : Fin (d + 1)) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  have hab : a ≤ b := fun j ↦ by dsimp [a, b]; linarith only [hp]
  have hbox : Set.Icc a b ⊆ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) :=
    (closedBox_subset_observationBall y n).trans Metric.ball_subset_closedBall
  have hface (i : Fin (d + 1)) (t : ℝ) (ht : t ∈ Set.Icc (a i) (b i)) :
      (∫ x in S i, f (i.insertNth t x)) ≤ B * ((3 : ℝ) ^ n) ^ d := by
    have : IsFiniteMeasure (volume.restrict (S i)) :=
      isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (S i))
      (f := fun x : Vec d ↦ f (i.insertNth t x)) (C := B) (by
        filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (S i)).measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact hf _ (hbox (observation_face_mapsTo_box a b i ht hx)))
    rw [Measure.real, Measure.restrict_apply_univ, observation_face_volume y n i] at h
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
  unfold cubeBoundaryAverage
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i : Fin (d + 1), (B * ((3 : ℝ) ^ n) ^ d + B * ((3 : ℝ) ^ n) ^ d) :=
      Finset.sum_le_sum fun i _ ↦ add_le_add (hface i _ ⟨le_rfl, hab i⟩) (hface i _ ⟨hab i, le_rfl⟩)
    _ = _ := by simp; ring

/-- Equation (3.28). The cell and increment observations are bounded by the oscillation on the observation
window. -/
theorem observation_le_oscillation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℤ) (z y e' υ : Vec (d + 1)) (r : ℝ),
      n + 2 ≤ m →
      (∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin (d + 1) → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) → υ ∈ cube 0 0 →
      ∀ (u : H1Function (cube z m)), ContinuousOn u.toFun (cube z m) →
        max |vecDot e' (volumeAverageVec (cube y n) u.grad)|
          (|u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - u.toFun (y + (3 : ℝ) ^ n • υ)| / r) ≤
      C * (3 : ℝ) ^ (-n) * Metric.diam (u.toFun '' Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)) := by
  obtain ⟨C, hC, h⟩ := observation_boundary_pairing d
  refine ⟨3 * C, by positivity, ?_⟩
  intro n m z y e' υ r hm hz hy hyz he hr hr' hυ u hu
  let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
  have hgeo := observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ
  have hsub : cube z (m - 1) ⊆ cube z m := by
    rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK : K ⊆ cube z m := hgeo.1.trans hsub
  have hyK : y ∈ K := Metric.mem_closedBall_self (by positivity)
  have hb : Bornology.IsBounded (u.toFun '' K) :=
    ((isCompact_closedBall y (5 / 6 * (3 : ℝ) ^ n)).image_of_continuousOn (hu.mono hK)).isBounded
  let B := Metric.diam (u.toFun '' K)
  have hB : 0 ≤ B := Metric.diam_nonneg
  have hf (x : Vec (d + 1)) (hx : x ∈ K) : |u.toFun x - u.toFun y| ≤ B := by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem hb (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hyK)
  have hface := cubeBoundaryAverage_le_of_bound y n (fun x ↦ |u.toFun x - u.toFun y|) hB
    (fun x hx ↦ by rw [abs_abs]; exact hf x hx)
  refine (h n m z y e' υ r hm hz hy hyz he hr hr' hυ u hu (u.toFun y)).trans ?_
  have htotal := add_le_add (add_le_add hface (hf _ hgeo.2.2.2)) (hf _ hgeo.2.2.1)
  calc
    _ ≤ C * (3 : ℝ) ^ (-n) * (B + B + B) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by dsimp only [B, K]; ring

end AZCondensed.Model
