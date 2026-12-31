module

public import SpontaneousStochasticity.FractionalForcing.Estimates
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Holderlocal.LoadNorm

/-! # The order-half fractional bound for the omission load -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Pairing
open scoped ENNReal

/-- Apply the local order-half load estimate on the expansion box itself,
with both prefactors normalized at its physical side length. -/
theorem exists_omission_half_load_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (j : ℤ) (F : Vec d → Vec d) (β : ℝ), 0 < β → β ≤ 1 / 4 →
        let U := openCube z ((3 : ℝ) ^ j)
        let Q := originCube d j
        let K := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
            euclideanDist p.1 p.2 ^ ((d : ℝ) + 1))
          ∂Gagliardo.gagliardoCubeMeasure Q
        ContinuousOn F (closure U) → K < ⊤ →
        MemLp (fun x => HilbertVec.ofVec (F (x + z))) 2 (normalizedCubeMeasure Q) ∧
          E < ∞ ∧ (3 : ℝ) ^ ((j : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal ≤
            C * (3 : ℝ) ^ ((1 - β) * (j : ℝ)) * K.toReal := by
  obtain ⟨C, hC, h⟩ := Holderlocal.holderlocal_centered_load d
  refine ⟨3 * C, by positivity, ?_⟩
  intro z j F β hβ hβ₁ U Q K E hF hK
  let m := j - 2
  have hm : m + 2 = j := by dsimp only [m]; ring
  have hh := h m z β hβ hβ₁ F
  dsimp only at hh
  rw [hm] at hh
  obtain ⟨hf, he, hb⟩ := hh hF hK
  refine ⟨hf, he, ?_⟩
  have hscale : (3 : ℝ) ^ ((j : ℝ) / 2) = 3 * (3 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show (j : ℝ) / 2 = 1 + (m : ℝ) / 2 by dsimp only [m]; push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hscale, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_
  have hpow : (3 : ℝ) ^ ((1 - β) * (m : ℝ)) ≤ (3 : ℝ) ^ ((1 - β) * (j : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by dsimp only [m]; push_cast; linarith) (by linarith only [hβ₁])
  calc
    _ = (3 * C) * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal := by change _ * (_ * _ * K.toReal) = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) ENNReal.toReal_nonneg

end SpontaneousStochasticity.Omit
