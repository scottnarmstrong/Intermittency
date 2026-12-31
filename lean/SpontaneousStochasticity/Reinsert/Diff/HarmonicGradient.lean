module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import Homogenization.Book.Ch03.Theorems.CoarsePoincare
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.EndPoints

/-! # The negative norm of the neutral adjoint gradient -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book Algsuperdiff.Section4.Support MeasureTheory
open Interfaces.Blocksetup
open scoped ENNReal

private theorem reinsertion_harmonic_energy {d : ℕ} (Q : TriadicCube d)
    (a : Ch03.CoeffFamily d) (v : Ch03.CubeSolution Q a) (ν : ℝ)
    (hs : ∀ x, symmPart ((a.coeffOn Q).toCoeffField x) = ν • (1 : Mat d)) :
    Ch03.solutionEnergyNorm Q a v =
      Real.sqrt (ν * volumeAverage (openCubeSet Q)
        (fun x => ‖HilbertVec.ofVec (v.toH1.grad x)‖ ^ 2)) := by
  change Real.sqrt (volumeAverage (openCubeSet Q) (fun x =>
    vecDot (v.toH1.grad x) (matVecMul (symmPart ((a.coeffOn Q).toCoeffField x)) (v.toH1.grad x)))) = _
  congr 1
  rw [← volumeAverage_smul]
  congr 1
  funext x
  change _ = ν * ‖HilbertVec.ofVec (v.toH1.grad x)‖ ^ 2
  rw [hs, matVecMul_smul_one, vecDot_smul_right, HilbertVec.norm_sq_eq_vecDot]

private theorem reinsertion_energy_normalization {ν σ ell E : ℝ} (hν : 0 < ν)
    (hσ : 0 < σ) (hell : 0 < ell) :
    Real.rpow ell (-(1 / 2 : ℝ)) * Real.sqrt (ν * E) =
      Real.sqrt (σ * ell⁻¹) * (Real.sqrt (ν / σ) * Real.sqrt E) := by
  change ell ^ (-(1 / 2 : ℝ)) * Real.sqrt (ν * E) = _
  rw [Real.rpow_neg hell.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
    ← Real.sqrt_mul (inv_nonneg.mpr hell.le),
    ← Real.sqrt_mul (div_nonneg hν.le hσ.le),
    ← Real.sqrt_mul (mul_nonneg hσ.le (inv_nonneg.mpr hell.le))]
  congr 1
  field_simp

/-- The order-(1/4) negative norm, including the depth-zero mean
gradient, is controlled by lower ellipticity times the block energy. -/
theorem reinsertion_harmonic_gradient_negative (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (ν σ : {v : ℝ // 0 < v})
        (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x),
      let Q := originCube d m
      let U := openCubeSet Q
      let a := blockCenteredCoeffFamily ν 0 k hskew false
      ∀ v : H1Function U,
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + k x) U v 0 →
      let L := σ.1 * (Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
      let D := Interfaces.Energy.blockNormalizedEnergy ν σ U v.grad
      ∀ N, cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) N v.grad ≤
        C * Real.sqrt L * D := by
  let C := Ch03.poincareDiscountFactor (1 / 4) (.finite 2)
  have hC : 0 < C := by
    change 0 < Real.rpow (Ch02.geometricDiscount (1 / 4) 2) _
    exact Real.rpow_pos_of_pos (geometricDiscount_pos (by norm_num)) _
  refine ⟨C, hC, ?_⟩
  intro m ν σ k hskew Q U a v hv L D N
  have ha (x : Vec d) : (a.coeffOn Q).toCoeffField x = ν.1 • (1 : Mat d) + k x := by
    dsimp only [a]
    rw [SpontaneousStochasticity.Blocksetup.block_centeredCoeff_apply, add_zero]
  let w : Ch03.CubeSolution Q a := ⟨v, ⟨⟨v, rfl⟩, by
    intro φ
    have H := hv φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at H
    simpa only [ha, Ch02.cubeDomain_coe] using H⟩⟩
  have hq : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hCcg := Ch03.coarsePoincareGradient_negativeBesov_le Q a (s := 1 / 4) w
    (by norm_num) hq
  have hsym (x : Vec d) : symmPart ((a.coeffOn Q).toCoeffField x) = ν.1 • (1 : Mat d) := by
    rw [ha, symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, hskew]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hgrad : Ch03.solutionGradientField w = v.grad := rfl
  rw [Ch03.scaleNormalizedNegativeBesovVectorNorm_finite_two_eq_cubeBesovNegativeVectorSeminormTwo,
    hgrad, Ch03.coarsePoincareGradientRHS, reinsertion_harmonic_energy Q a w ν hsym] at hCcg
  have hell := Ch02.lambdaSq_pos Q a (s := 1 / 4) (q := .finite 2) (by norm_num) hq
  change _ ≤ C * Real.rpow (Ch02.lambdaSq Q (1 / 4) (.finite 2) a) (-(1 / 2 : ℝ)) *
    Real.sqrt (ν.1 * volumeAverage U (fun x => ‖HilbertVec.ofVec (v.grad x)‖ ^ 2)) at hCcg
  rw [mul_assoc, reinsertion_energy_normalization ν.2 σ.2 hell, ← mul_assoc] at hCcg
  have hm : MemLp v.grad 2 (normalizedCubeMeasure Q) :=
    MemLp.of_eval fun i => v.grad_memL2_normalizedCubeMeasure i
  exact (cubeBesovNegativeVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove Q (1 / 4) v.grad
    (cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q
      (by norm_num) v.grad hm) N).trans hCcg

end SpontaneousStochasticity.Reinsert
