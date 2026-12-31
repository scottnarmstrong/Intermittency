module

public import Homogenization.Sobolev.Fractional.BesovLeGagliardo
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualFieldPairing
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualBesovBound

/-! # Fractional estimates for the localized reinsertion pairing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Gagliardo Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal

/-- The order-`1/4`, `p = 2` scalar estimate from (C.3), uniformly
in the truncation depth of the overlapping Besov seminorm. -/
theorem reinsertion_quarter_partial_besov_sq_le_gagliardo {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {f : Vec d → ℝ} (hf : Measurable f)
    (hf₂ : MemLp f 2 (normalizedCubeMeasure Q)) (N : ℕ) :
    ENNReal.ofReal (cubeBesovOverlapPartialSeminorm Q (1 / 4) 2 2 N f ^ (2 : ℝ)) ≤
      2 * 3 ^ d * cubeGagliardoESeminorm Q (1 / 4) 2 f ^ (2 : ℝ) := by
  simpa only [ENNReal.toReal_ofNat] using
    ofReal_partialSeminorm_rpow_le_gagliardo Q (s := 1 / 4) (by norm_num)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp) hf hf₂ N

/-- The order-1/4 scalar comparison with the full overlapping Besov
seminorm in (C.3). -/
theorem reinsertion_quarter_besov_sq_le_gagliardo {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {f : Vec d → ℝ} (hf : Measurable f)
    (hf₂ : MemLp f 2 (normalizedCubeMeasure Q)) :
    ENNReal.ofReal (cubeBesovOverlapSeminorm Q (1 / 4) 2 2 f ^ 2) ≤
      2 * 3 ^ d * cubeGagliardoESeminorm Q (1 / 4) 2 f ^ 2 := by
  let G := cubeGagliardoESeminorm Q (1 / 4) 2 f
  let K := (2 : ℝ≥0∞) * 3 ^ d * G ^ 2
  change _ ≤ K
  by_cases h : K = ⊤
  · rw [h]
    exact le_top
  have hG : G ≠ ⊤ := by
    intro ht
    apply h
    simp [K, ht]
  have hbdd := besovOverlapSeminormValueSet_bddAbove_of_gagliardo Q (s := 1 / 4)
    (by norm_num) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp) hf hf₂ hG
  have hnon := cubeBesovOverlapSeminorm_nonneg_of_bddAbove Q (1 / 4) 2 2 f hbdd
  have hB : cubeBesovOverlapSeminorm Q (1 / 4) 2 2 f ≤ Real.sqrt K.toReal := by
    apply csSup_le
    · exact ⟨cubeBesovOverlapPartialSeminorm Q (1 / 4) 2 2 0 f, ⟨0, rfl⟩⟩
    rintro _ ⟨N, rfl⟩
    refine (Real.le_sqrt (cubeBesovOverlapPartialSeminorm_nonneg Q (1 / 4) 2 2 N f)
      ENNReal.toReal_nonneg).mpr ?_
    apply (ENNReal.ofReal_le_iff_le_toReal h).mp
    simpa only [Real.rpow_two, ENNReal.rpow_two] using
      reinsertion_quarter_partial_besov_sq_le_gagliardo Q hf hf₂ N
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnon hB 2)).trans_eq (by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h])

/-- The order-`1/4`, `p = 2` dual estimate from (C.12) for the actual
fractional Sobolev test in the normalized cube pairing. -/
theorem reinsertion_quarter_pairing_le_negative_besov {d : ℕ}
    (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
    ∀ G : CubeEuclideanWspL2Field Q s FiniteLpExponent.two,
      ENNReal.ofReal |cubeEuclideanNormalizedFieldPairing F G| ≤
        cubeEuclideanNegativeWspSmoothDualBesovConstant d *
          cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F *
          cubeEuclideanWspFullENorm Q s FiniteLpExponent.two G.toField := by
  intro s
  let estimate (p : FiniteLpExponent) : Prop :=
    ∀ G : CubeEuclideanWspL2Field Q s p,
      ENNReal.ofReal |cubeEuclideanNormalizedFieldPairing F G| ≤
        cubeEuclideanNegativeWspSmoothDualBesovConstant d *
          cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F *
          cubeEuclideanWspFullENorm Q s p G.toField
  have h : estimate FiniteLpExponent.two.conjugate := fun G =>
    (ennreal_ofReal_abs_cubeEuclideanNormalizedFieldPairing_le F G).trans
      (mul_le_mul_left
        (cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
          d Q s FiniteLpExponent.two F) _)
  rw [FiniteLpExponent.conjugate_two] at h
  exact h

end SpontaneousStochasticity.Reinsert
