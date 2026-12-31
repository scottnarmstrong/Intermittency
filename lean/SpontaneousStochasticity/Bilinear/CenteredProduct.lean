module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.CoarseGraining.Definitions
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Hölder control of the centered part of the interior load -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Pairing Set
open scoped ENNReal

private theorem product_increment {d : ℕ} (a b : ℝ) (u v : HilbertVec d) :
    ‖a • u - b • v‖ ≤ |a - b| * ‖u‖ + |b| * ‖u - v‖ := by
  have h : a • u - b • v = (a - b) • u + b • (u - v) := by
    rw [sub_smul, smul_sub]
    abel
  rw [h]
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le ((a - b) • u) (b • (u - v))

/-- Quantitative Hölder product rule for the centered upper-shell load in
sections/06-rate.tex:390–392. The bound preserves the factor of the cell
diameter multiplying the Lipschitz bound on the divergence field. -/
theorem bilinear_centered_load_holder {d : ℕ} (z : Vec d) {r α A B : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    {u : Vec d → ℝ} {D : Vec d → Vec d} :
    let U := openCube z r
    IntegrableOn u U →
    pairingHolderSeminormOn U α u < ⊤ →
    (∀ x ∈ U, ‖HilbertVec.ofVec (D x)‖ ≤ A) →
    (∀ x ∈ U, ∀ y ∈ U,
      ‖HilbertVec.ofVec (D x) - HilbertVec.ofVec (D y)‖ ≤ B * euclideanDist x y) →
    pairingHolderSeminormOn U α
      (fun x => HilbertVec.ofVec ((u x - volumeAverage U u) • D x)) ≤
      ENNReal.ofReal ((pairingHolderSeminormOn U α u).toReal * (A + ((d : ℝ) * r) * B)) := by
  intro U hu hH hnorm hLip
  let P := (pairingHolderSeminormOn U α u).toReal
  let R := (d : ℝ) * r
  let b := volumeAverage U u
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hv := Classical.volume_openCube_side z hr
  have hμ : MeasurableSet U := by
    dsimp only [U]
    rw [Classical.openCube_eq_supBall _ hr]
    exact Metric.isOpen_ball.measurableSet
  have hc : ∀ y ∈ U, |u y - b| ≤ P * R ^ α := by
    intro y hy
    apply Perturb.perturb_sub_average_le hμ
      (by dsimp only [U]; rw [hv]; exact ENNReal.ofReal_ne_top)
      (by dsimp only [U]; rw [hv, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]; exact pow_pos hr _) hu
    intro x hx
    have h := Perturb.perturb_pair_norm_le hH hy hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (Perturb.perturb_cube_diameter hr hy hx) hα.le) hP)
  apply Perturb.perturb_holder_le_of_pairs
  intro x hx y hy
  let t := euclideanDist x y
  have ht := euclideanDist_nonneg x y
  have hpow : t ≤ R ^ (1 - α) * t ^ α := by
    simpa only [Real.rpow_one] using Perturb.perturb_holder_power_le hr hα hα₁ hx hy
  have hrpow : R ^ α * R ^ (1 - α) = R := by
    rcases eq_or_lt_of_le hR with h | h
    · rw [← h, Real.zero_rpow hα.ne', zero_mul]
    · rw [← Real.rpow_add h, add_sub_cancel, Real.rpow_one]
  have hxy := Perturb.perturb_pair_norm_le hH hx hy
  rw [Real.norm_eq_abs] at hxy
  have hmap (x : Vec d) :
      HilbertVec.ofVec ((u x - b) • D x) = (u x - b) • HilbertVec.ofVec (D x) :=
    (HilbertVec.ofVecL d).map_smul _ _
  change ‖HilbertVec.ofVec ((u x - b) • D x) - HilbertVec.ofVec ((u y - b) • D y)‖ ≤ _
  rw [hmap, hmap]
  calc
    _ ≤ |u x - u y| * ‖HilbertVec.ofVec (D x)‖ +
        |u y - b| * ‖HilbertVec.ofVec (D x) - HilbertVec.ofVec (D y)‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        product_increment (u x - b) (u y - b) (HilbertVec.ofVec (D x)) (HilbertVec.ofVec (D y))
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * t) :=
      add_le_add (mul_le_mul hxy (hnorm x hx) (norm_nonneg _)
        (mul_nonneg hP (Real.rpow_nonneg ht _)))
        (mul_le_mul (hc y hy) (hLip x hx y hy) (norm_nonneg _)
          (mul_nonneg hP (Real.rpow_nonneg hR _)))
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * (R ^ (1 - α) * t ^ α)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB)
        (mul_nonneg hP (Real.rpow_nonneg hR _)))
    _ = P * (A + R * B) * t ^ α := by
      linear_combination P * B * t ^ α * hrpow

end SpontaneousStochasticity.Bilinear
