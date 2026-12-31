module

public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy

/-!
# Uniform one-cell bounds

The near-field argument of `05-preliminaries.tex:504` gives a uniform
gradient bound and modulus before inserting the spatial weights.
-/

public section

open Homogenization MeasureTheory Set
open scoped ENNReal

namespace AnomalousScaling.Prelim.ShellDecay

/-- On a restricted observation set, the gradient energy is at most the full energy. -/
theorem shellGradient_restrict_norm_le {d : ℕ} {W A : Set (Vec d)}
    (u : H1Function W) (hA : A ⊆ W) :
    (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2 (volume.restrict A)).toReal ≤
      ‖u.gradToHilbertVectorL2‖ := by
  have h := eLpNorm_mono_measure (fun y => HilbertVec.ofVec (u.grad y))
    (Measure.restrict_mono_set volume hA) (p := 2)
  change _ ≤ eLpNorm (hilbertifyVecField u.grad) 2 (volume.restrict W) at h
  rw [CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2] at h
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- The uniform bounds in line 504 hold for the same representative furnished by
the local theorem, with its weight formulas still available at other scales. -/
theorem shellUniform_of_local_energy {d : ℕ} {b : Vec d} {S C E χ : ℝ}
    (hS : 0 < S) (hC : 0 < C) (hE : 0 ≤ E) (hχ : 0 ≤ χ)
    (u : H10Function (axisCube b S)) (g : Vec d → Vec d)
    (henergy : ‖u.toH1Function.gradToHilbertVectorL2‖ ≤
      E * χ * (min 1 S) ^ (1 + (d : ℝ) / 2))
    (hloc : ∀ x ∈ axisCube b S, ∀ t : ℝ, 0 < t → t ≤ C⁻¹ * S →
      ‖HilbertVec.ofVec (g x)‖ ≤ C * (t ^ (-(d : ℝ) / 2) *
          (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
            (volume.restrict (axisCube b S ∩ euclideanBall x (2 * t)))).toReal +
          t * ((d : ℝ) * χ)) ∧
        ∀ x' ∈ axisCube b S, 0 < ‖HilbertVec.ofVec (x - x')‖ →
          ‖HilbertVec.ofVec (x - x')‖ ≤ t / 2 →
          ‖HilbertVec.ofVec (g x - g x')‖ ≤ C * ‖HilbertVec.ofVec (x - x')‖ *
            (t ^ (-1 - (d : ℝ) / 2) *
              (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
                (volume.restrict (axisCube b S ∩ euclideanBall x (2 * t)))).toReal +
              (1 + Real.log (t / ‖HilbertVec.ofVec (x - x')‖)) * ((d : ℝ) * χ))) :
    let K := max 1 C
    let B := C * (E * K ^ ((d : ℝ) / 2) + (d : ℝ))
    let D := C * (E * K ^ (1 + (d : ℝ) / 2) + (d : ℝ)) + 4 * K * B
    (∀ x ∈ axisCube b S, ‖HilbertVec.ofVec (g x)‖ ≤ B * χ * min 1 S) ∧
    ∀ x ∈ axisCube b S, ∀ x' ∈ axisCube b S,
      let r := ‖HilbertVec.ofVec (x - x')‖
      0 < r → r ≤ 1 →
        ‖HilbertVec.ofVec (g x - g x')‖ ≤ D * χ * r * (1 + Real.log r⁻¹) := by
  dsimp only
  set K := max 1 C
  set m := min 1 S
  set B := C * (E * K ^ ((d : ℝ) / 2) + (d : ℝ))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hm : 0 < m := lt_min zero_lt_one hS
  have hmK : m ≤ K := (min_le_left _ _).trans (le_max_left _ _)
  let t := m / K
  have ht : 0 < t := div_pos hm hK
  have ht₁ : t ≤ 1 := (div_le_one hK).2 hmK
  have htS : t ≤ C⁻¹ * S := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hK.le |>.trans
      (div_le_div_of_nonneg_left hS.le hC (le_max_right _ _))
  have hb (x : Vec d) : (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
      (volume.restrict (axisCube b S ∩ euclideanBall x (2 * t)))).toReal ≤
      E * χ * m ^ (1 + (d : ℝ) / 2) :=
    (shellGradient_restrict_norm_le u.toH1Function inter_subset_left).trans henergy
  have hp (s : ℝ) : t ^ (-s) * m ^ (1 + (d : ℝ) / 2) =
      K ^ s * m ^ (1 + (d : ℝ) / 2 - s) := by
    rw [show t = m / K from rfl, Real.div_rpow hm.le hK.le,
      Real.rpow_neg hm.le, Real.rpow_neg hK.le, div_inv_eq_mul, mul_comm (m ^ s)⁻¹,
      mul_assoc, mul_comm (m ^ s)⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub hm]
  have hval : ∀ x ∈ axisCube b S, ‖HilbertVec.ofVec (g x)‖ ≤ B * χ * m := by
    intro x hx
    refine (hloc x hx t ht htS).1.trans ?_
    have hpow := hp ((d : ℝ) / 2)
    rw [show 1 + (d : ℝ) / 2 - (d : ℝ) / 2 = 1 by ring, Real.rpow_one] at hpow
    have hT : t ≤ m := div_le_self hm.le (le_max_left _ _)
    calc
      _ ≤ C * (t ^ (-(d : ℝ) / 2) * (E * χ * m ^ (1 + (d : ℝ) / 2)) +
          m * ((d : ℝ) * χ)) := by gcongr; exact hb x
      _ = _ := by
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
        rw [mul_left_comm (t ^ (-((d : ℝ) / 2))) (E * χ), hpow]
        dsimp only [B]
        ring
  refine ⟨hval, ?_⟩
  intro x hx x' hx' hr hr₁
  set r := ‖HilbertVec.ofVec (x - x')‖
  have hlog : 0 ≤ Real.log r⁻¹ := Real.log_nonneg ((one_le_inv₀ hr).2 hr₁)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  by_cases hrt : r ≤ t / 2
  · have hpow := hp (1 + (d : ℝ) / 2)
    rw [sub_self, Real.rpow_zero, mul_one] at hpow
    have hlogt : Real.log (t / r) ≤ Real.log r⁻¹ :=
      Real.log_le_log (div_pos ht hr) (by rwa [← one_div, div_le_div_iff_of_pos_right hr])
    refine ((hloc x hx t ht htS).2 x' hx' hr hrt).trans ?_
    calc
      _ ≤ C * r * (t ^ (-1 - (d : ℝ) / 2) * (E * χ * m ^ (1 + (d : ℝ) / 2)) +
          (1 + Real.log r⁻¹) * ((d : ℝ) * χ)) := by gcongr; exact hb x
      _ = C * r * (E * χ * K ^ (1 + (d : ℝ) / 2) +
          (1 + Real.log r⁻¹) * ((d : ℝ) * χ)) := by
        rw [show -1 - (d : ℝ) / 2 = -(1 + (d : ℝ) / 2) by ring,
          mul_left_comm (t ^ (-(1 + (d : ℝ) / 2))) (E * χ), hpow]
      _ ≤ _ := by
        have hbase : 0 ≤ E * χ * K ^ (1 + (d : ℝ) / 2) := by positivity
        have habsorb := mul_nonneg hbase hlog
        have hpad : 0 ≤ 4 * K * B * χ * r * (1 + Real.log r⁻¹) := by positivity
        calc
          _ ≤ C * r * ((E * χ * K ^ (1 + (d : ℝ) / 2)) * (1 + Real.log r⁻¹) +
              (1 + Real.log r⁻¹) * ((d : ℝ) * χ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
            rw [mul_add, mul_one]
            exact le_add_of_nonneg_right habsorb
          _ ≤ _ := by
            calc
              _ = C * (E * K ^ (1 + (d : ℝ) / 2) + (d : ℝ)) * χ * r *
                  (1 + Real.log r⁻¹) := by ring
              _ ≤ _ := by
                rw [add_mul, add_mul, add_mul]
                exact le_add_of_nonneg_right hpad
  · have hmle : m ≤ 2 * K * r := by
      have hh := (div_le_iff₀ hK).1 (show m / K ≤ 2 * r by linarith only [lt_of_not_ge hrt])
      linarith only [hh]
    have htriangle : ‖HilbertVec.ofVec (g x - g x')‖ ≤
        ‖HilbertVec.ofVec (g x)‖ + ‖HilbertVec.ofVec (g x')‖ := by
      change ‖HilbertVec.ofVecL d (g x - g x')‖ ≤ _
      rw [map_sub]
      exact norm_sub_le _ _
    calc
      _ ≤ B * χ * m + B * χ * m := htriangle.trans (add_le_add (hval x hx) (hval x' hx'))
      _ ≤ B * χ * (2 * K * r) + B * χ * (2 * K * r) := add_le_add (mul_le_mul_of_nonneg_left hmle (by positivity))
          (mul_le_mul_of_nonneg_left hmle (by positivity))
      _ = 4 * K * B * χ * r := by ring
      _ ≤ (4 * K * B * χ * r) * (1 + Real.log r⁻¹) :=
        le_mul_of_one_le_right (by positivity) (by linarith only [hlog])
      _ ≤ _ := by
        rw [add_mul, add_mul, add_mul]
        exact le_add_of_nonneg_left (by positivity)

end AnomalousScaling.Prelim.ShellDecay
