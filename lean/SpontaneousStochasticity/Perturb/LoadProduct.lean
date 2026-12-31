module

public import SpontaneousStochasticity.Perturb.DivergenceBound
public import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Viscous.Data.Freezing

/-! # The half-Hölder seminorm of the centered perturbation load -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Pairing
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section5.Support (matFieldDiv)
open SpontaneousStochasticity.Classical
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem perturb_norm_weighted_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x y : E) :
    ‖a • x - b • y‖ ≤ |a - b| * ‖x‖ + |b| * ‖x - y‖ := by
  rw [show a • x - b • y = (a - b) • x + b • (x - y) by rw [sub_smul, smul_sub]; abel]
  simpa only [norm_smul, Real.norm_eq_abs] using
    norm_add_le ((a - b) • x) (b • (x - y))

private theorem perturb_weighted_cube_bound {x y z : Vec d} {r α P A B : ℝ}
    (hr : 0 < r) (hα : 1 / 2 ≤ α) (hP : 0 ≤ P)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x ∈ openCube z r) (hy : y ∈ openCube z r)
    {w : Vec d → ℝ} {D : Vec d → HilbertVec d}
    (hw : |w x - w y| ≤ P * euclideanDist x y ^ α)
    (hyw : |w y| ≤ P * ((d : ℝ) * r) ^ α)
    (hDx : ‖D x‖ ≤ A) (hDxy : ‖D x - D y‖ ≤ B * euclideanDist x y) :
    ‖w x • D x - w y • D y‖ ≤
      P * ((d : ℝ) * r) ^ (α - 1 / 2) * (A + ((d : ℝ) * r) * B) *
        euclideanDist x y ^ (1 / 2 : ℝ) := by
  let R := (d : ℝ) * r
  let t := euclideanDist x y
  have ht : 0 ≤ t := euclideanDist_nonneg _ _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpow : t ^ α ≤ R ^ (α - 1 / 2) * t ^ (1 / 2 : ℝ) :=
    perturb_holder_power_le hr (by norm_num) hα hx hy
  have hhalf : t ≤ R ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      perturb_holder_power_le (α := 1) hr (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hx hy
  have he : R ^ α * R ^ (1 / 2 : ℝ) = R ^ (α - 1 / 2) * R := by
    rcases eq_or_lt_of_le hR with h | h
    · simp only [← h, Real.zero_rpow (by linarith only [hα] : α ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
    · calc
        _ = R ^ (α + 1 / 2) := (Real.rpow_add h _ _).symm
        _ = R ^ (α - 1 / 2 + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add h, Real.rpow_one]
  calc
    _ ≤ |w x - w y| * ‖D x‖ + |w y| * ‖D x - D y‖ := perturb_norm_weighted_sub _ _ _ _
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * t) :=
      add_le_add (mul_le_mul hw hDx (norm_nonneg _) (mul_nonneg hP (Real.rpow_nonneg ht _)))
        (mul_le_mul hyw hDxy (norm_nonneg _) (mul_nonneg hP (Real.rpow_nonneg hR _)))
    _ ≤ (P * (R ^ (α - 1 / 2) * t ^ (1 / 2 : ℝ))) * A +
        (P * R ^ α) * (B * (R ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hP) hA)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf hB)
          (mul_nonneg hP (Real.rpow_nonneg hR _)))
    _ = _ := by
      change _ = P * R ^ (α - 1 / 2) * (A + R * B) * t ^ (1 / 2 : ℝ)
      linear_combination P * B * t ^ (1 / 2 : ℝ) * he

/-- On a scale-(j) subcube, the load after moving the perturbation has the
half-Hölder size needed by the local depth estimate. -/
theorem perturb_load_product [NeZero d] {m j : ℤ} (hjm : j ≤ m) (z y : Vec d)
    {s α : ℝ} (hs : 0 < s) (hα : α ∈ Icc (1 / 2 : ℝ) 1)
    {h : Vec d → Mat d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hQsub : openCube y ((3 : ℝ) ^ j) ⊆ openCube z ((3 : ℝ) ^ (m + 2)))
    (hh : ContDiffOn ℝ 1 h (closure (openCube z ((3 : ℝ) ^ (m + 2)))))
    (hD : ContinuousOn (fderivWithin ℝ h (closure (openCube z ((3 : ℝ) ^ (m + 2)))))
      (closure (openCube z ((3 : ℝ) ^ (m + 2)))))
    (hLip : ∃ J : ℝ, 0 ≤ J ∧ ∀ x ∈ openCube z ((3 : ℝ) ^ (m + 2)),
      ∀ t ∈ openCube z ((3 : ℝ) ^ (m + 2)),
        ShellField.matrixDerivativeNorm
          (fderivWithin ℝ h (closure (openCube z ((3 : ℝ) ^ (m + 2)))) x -
            fderivWithin ℝ h (closure (openCube z ((3 : ℝ) ^ (m + 2)))) t) ≤ J * vecNorm (x - t))
    (hv : IntegrableOn v (openCube y ((3 : ℝ) ^ j))) {P G : ℝ} (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hvH : ∀ x ∈ openCube y ((3 : ℝ) ^ j), ∀ t ∈ openCube y ((3 : ℝ) ^ j),
      |v x - v t| ≤ P * euclideanDist x t ^ α)
    (hgH : ∀ x ∈ openCube y ((3 : ℝ) ^ j), ∀ t ∈ openCube y ((3 : ℝ) ^ j),
      ‖HilbertVec.ofVec (g x) - HilbertVec.ofVec (g t)‖ ≤ G * euclideanDist x t ^ α) :
    let Q := openCube y ((3 : ℝ) ^ j)
    let g' := fun x => g x + (v x - volumeAverage Q v) • matFieldDiv h x
    Holdercut.holdercutDataSeminorm Q g' ≤
      ENNReal.ofReal ((d : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ ((α - 1 / 2) * (j : ℝ)) *
        (G + s * (3 : ℝ) ^ (-m) * perturbSize m z s h * P)) := by
  intro Q g'
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let D := fderivWithin ℝ h (closure U)
  let A := perturbDerivSize U D
  let B := perturbDerivLip U D
  let H := perturbSize m z s h
  let R := (d : ℝ) * (3 : ℝ) ^ j
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd₀ := zero_lt_one.trans_le hd
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : IsOpen U := by
    change IsOpen (openCube z ((3 : ℝ) ^ (m + 2)))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  obtain ⟨J, hJ, hLip⟩ := hLip
  obtain ⟨hA, hB, hval, hdlip⟩ := perturb_deriv_bounds (z := z)
    (r := (3 : ℝ) ^ (m + 2)) (by positivity) hJ hD hLip
  obtain ⟨hdiv, hdivdiff⟩ := perturb_matFieldDiv_bounds hU hh
  have hQm : MeasurableSet Q := by
    change MeasurableSet (openCube y ((3 : ℝ) ^ j))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hQvol := volume_openCube_side y (show 0 < (3 : ℝ) ^ j by positivity)
  have hQpos : 0 < (volume Q).toReal := by
    change 0 < (volume (openCube y ((3 : ℝ) ^ j))).toReal
    rw [hQvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let w (x : Vec d) := v x - volumeAverage Q v
  have hw (x : Vec d) (hx : x ∈ Q) : |w x| ≤ P * R ^ α := by
    apply perturb_sub_average_le hQm (hQvol.trans_ne ENNReal.ofReal_ne_top) hQpos hv
    intro t ht
    exact (hvH x hx t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (perturb_cube_diameter (by positivity) hx ht)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hα.1)) hP)
  have hp : R ^ (α - 1 / 2) ≤ (d : ℝ) * (3 : ℝ) ^ ((α - 1 / 2) * (j : ℝ)) := by
    change ((d : ℝ) * (3 : ℝ) ^ j) ^ (α - 1 / 2) ≤ _
    rw [Real.mul_rpow hd₀.le (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      mul_comm (j : ℝ)]
    exact mul_le_mul_of_nonneg_right (by
      nth_rw 2 [← Real.rpow_one (d : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hd (by linarith only [hα.2])) (by positivity)
  have hsum : A + R * B ≤ (d : ℝ) * (s * (3 : ℝ) ^ (-m) * H) := by
    have hzm : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hjm
    have hv : s * (3 : ℝ) ^ (-m) * H = A + (3 : ℝ) ^ m * B := by
      have h₃ : (3 : ℝ) ^ m ≠ 0 := by positivity
      change s * (3 : ℝ) ^ (-m) * (s⁻¹ * ((3 : ℝ) ^ m * A + (3 : ℝ) ^ (2 * m) * B)) = _
      rw [show 2 * m = m + m by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_neg]
      field_simp
    rw [hv, mul_add]
    exact add_le_add (le_mul_of_one_le_left hA hd) (by
      change ((d : ℝ) * (3 : ℝ) ^ j) * B ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzm hB) hd₀.le)
  have hsize : 0 ≤ H := by
    change 0 ≤ s⁻¹ * ((3 : ℝ) ^ m * A + (3 : ℝ) ^ (2 * m) * B)
    positivity
  rw [perturb_half_holder_data]
  apply perturb_holder_le_of_pairs
  intro x hx t ht
  let b (q : Vec d) := HilbertVec.ofVec (matFieldDiv h q)
  have hbx : ‖b x‖ ≤ (d : ℝ) ^ 2 * A :=
    (hdiv x (hQsub hx)).trans (mul_le_mul_of_nonneg_left (hval x (hQsub hx)) (sq_nonneg _))
  have hbxt : ‖b x - b t‖ ≤ (((d : ℝ) ^ 2) * B) * euclideanDist x t := by
    refine (hdivdiff x (hQsub hx) t (hQsub ht)).trans ?_
    rw [mul_assoc, euclideanDist, ← Viscous.viscous_vecNorm_eq_euclideanNorm]
    exact mul_le_mul_of_nonneg_left (hdlip x (hQsub hx) t (hQsub ht)) (sq_nonneg _)
  have hprod := perturb_weighted_cube_bound (w := w) (D := b) (by positivity) hα.1 hP
    (mul_nonneg (sq_nonneg _) hA) (mul_nonneg (sq_nonneg _) hB) hx ht
    (by simpa only [w, sub_sub_sub_cancel_right] using hvH x hx t ht) (hw t ht) hbx hbxt
  have hvec (q : Vec d) :
      HilbertVec.ofVec (g' q) = HilbertVec.ofVec (g q) + w q • b q := by
    change (HilbertVec.ofVecL d) (g q + w q • matFieldDiv h q) = _
    rw [map_add, map_smul]
    rfl
  simp only [Function.comp_apply, hvec]
  rw [add_sub_add_comm]
  set p := (3 : ℝ) ^ ((α - 1 / 2) * (j : ℝ))
  have hp₀ : 0 ≤ p := by positivity
  have ht₀ := Real.rpow_nonneg (euclideanDist_nonneg x t) (1 / 2 : ℝ)
  let S := s * (3 : ℝ) ^ (-m) * H
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hd₄ : (d : ℝ) ≤ (d : ℝ) ^ (4 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hd (show (1 : ℕ) ≤ 4 by decide)
  have hg' : ‖HilbertVec.ofVec (g x) - HilbertVec.ofVec (g t)‖ ≤
      (d : ℝ) ^ (4 : ℕ) * p * G * euclideanDist x t ^ (1 / 2 : ℝ) := by
    refine (hgH x hx t ht).trans ((mul_le_mul_of_nonneg_left
      (perturb_holder_power_le (by positivity) (by norm_num) hα.1 hx ht) hG).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht₀
    rw [mul_comm G]
    exact mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_right hd₄ hp₀)) hG
  have hb' : ‖w x • b x - w t • b t‖ ≤
      (d : ℝ) ^ (4 : ℕ) * p * (S * P) * euclideanDist x t ^ (1 / 2 : ℝ) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hp hP) hsum (by positivity)
      (mul_nonneg hP (mul_nonneg hd₀.le hp₀))
    refine hprod.trans (mul_le_mul_of_nonneg_right ?_ ht₀)
    calc
      _ = ((d : ℝ) ^ 2) * ((P * R ^ (α - 1 / 2)) * (A + R * B)) := by ring
      _ ≤ ((d : ℝ) ^ 2) * ((P * ((d : ℝ) * p)) * ((d : ℝ) * S)) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add hg' hb').trans_eq (by dsimp only [S]; ring))

end SpontaneousStochasticity.Perturb
