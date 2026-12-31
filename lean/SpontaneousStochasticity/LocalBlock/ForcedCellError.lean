module

public import SpontaneousStochasticity.FractionalForcing.Estimates
public import Algsuperdiff.Section4.Support.Dirichlet
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Holderlocal.LoadNorm

/-! # The zero-trace force error on the child cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The Hölder load controls both the normalized energy and the
normalized value of the zero-trace force correction in line 521. The
value scale is the child side, two triadic levels below the test domain. -/
theorem localBlock_forcedCellError (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (A : CoeffField d)
      (ν σ lam Lam β : ℝ), 0 < ν → 0 < σ → 0 < β → β ≤ 1 / 4 →
      let Q := openCube z ((3 : ℝ) ^ j)
      IsEllipticFieldOn lam Lam Q A →
      (∀ x ∈ Q, symmPart (A x) = ν • (1 : Mat d)) →
      ∀ (F : Vec d → Vec d) (w : H10Function Q),
        IsDivFormWeakSolutionOn A Q w.toH1Function F →
        ContinuousOn F (closure Q) →
        let K := Pairing.pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F)
        K < ⊤ →
        let L := σ * (lambdaSq (originCube d j) (1 / 4) (.finite 2) (fun x => A (x + z)))⁻¹
        let B := σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ)) * K.toReal
        0 ≤ L →
        Real.sqrt (ν / σ) * normalizedL2On Q
          (fun x => euclideanNorm (w.toH1Function.grad x)) ≤ C * Real.sqrt L * B ∧
        (3 : ℝ) ^ (-(j - 2)) * normalizedL2On Q w.toH1Function.toFun ≤ C * L * B := by
  obtain ⟨C₀, hC₀, hE⟩ := FractionalForcing.exists_normalized_half_zero_trace_openCube d
  obtain ⟨C₁, hC₁, hL⟩ := Holderlocal.holderlocal_centered_load d
  refine ⟨27 * C₀ * C₁, by positivity, ?_⟩
  intro z j A ν σ lam Lam β hν hσ hβ hβ₁ Q hA hAν F w hw hF K hK L B hL₀
  let m := j - 2
  have hm : m + 2 = j := by dsimp [m]; omega
  have hF' : ContinuousOn F (closure (openCube z ((3 : ℝ) ^ (m + 2)))) := by rwa [hm]
  have hK' : Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ (m + 2)))
      (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ := by rwa [hm]
  have hload := hL m z β hβ hβ₁ F hF' hK'
  rw [hm] at hload
  obtain ⟨hF₂, hFE, hbound⟩ := hload
  let E := ∫⁻ p : Vec d × Vec d,
    ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
      euclideanDist p.1 p.2 ^ ((d : ℝ) + 1)) ∂Gagliardo.gagliardoCubeMeasure (originCube d j)
  let D := σ⁻¹ * ((3 : ℝ) ^ ((j : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal)
  have he : (3 : ℝ) ^ ((j : ℝ) / 2) = 3 * (3 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show (j : ℝ) / 2 = 1 + (m : ℝ) / 2 by dsimp [m]; push_cast; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : (3 : ℝ) ^ ((1 - β) * (m : ℝ)) ≤ (3 : ℝ) ^ ((1 - β) * (j : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by dsimp [m]; omega)) (by linarith)
  have hD : D ≤ 3 * C₁ * B := by
    dsimp only [D]
    rw [he]
    calc
      _ = 3 * σ⁻¹ * ((3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal) := by ring
      _ ≤ 3 * σ⁻¹ * (C₁ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ _ := by
        dsimp only [B]
        calc
          _ ≤ 3 * σ⁻¹ * (C₁ * (3 : ℝ) ^ ((1 - β) * (j : ℝ)) * K.toReal) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hC₁.le)
                ENNReal.toReal_nonneg) (by positivity)
          _ = _ := by ring
  have hw' : IsZeroTraceDirichletRhsWeakSolution A Q w (-F) :=
    (isZeroTraceDirichletRhsWeakSolution_iff_isDivFormWeakSolutionOn
      (fun _ => rfl)).mpr hw
  obtain ⟨hg, hv⟩ := hE z j A F w lam Lam ν σ hA hw' hν hσ hAν hF₂ hFE
  change _ ≤ C₀ * Real.sqrt L * D at hg
  change _ ≤ C₀ * L * D at hv
  refine ⟨hg.trans ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
    have h := mul_nonneg (Real.sqrt_nonneg L) hB
    nlinarith only [mul_nonneg (mul_nonneg hC₀.le hC₁.le) h]
  · have hscale : (3 : ℝ) ^ (-(j - 2)) = 9 * (3 : ℝ) ^ (-j) := by
      rw [show -(j - 2) = 2 + -j by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    rw [hscale, mul_assoc]
    calc
      _ ≤ 9 * (C₀ * L * D) := mul_le_mul_of_nonneg_left hv (by norm_num)
      _ ≤ 9 * (C₀ * L * (3 * C₁ * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by norm_num)
      _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
