module

public import SpontaneousStochasticity.Energygood.OverlapNegativeSum
public import SpontaneousStochasticity.Energygood.OverlapOscillationLocal
import Homogenization.Sobolev.Fractional.AssemblyPieces
import Homogenization.Ambient.HilbertFinite
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds

/-! # The 3/4 overlap depth supremum from the quarter-order gradient norm -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory
open scoped ENNReal

private theorem energygood_overlap_length_eq {d : ℕ} {Q S : TriadicCube d} {j : ℕ}
    (hS : S ∈ ScalarOverlap.centersAtDepth Q j) :
    cubeScaleFactor (originCube d (S.scale + 1)) = (3 : ℝ) ^ (Q.scale - (j : ℤ)) := by
  rw [cubeScaleFactor_originCube]
  have h := scale_eq_sub_of_mem_descendantsAtDepth (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hS)
  congr 1
  omega

private theorem energygood_overlap_weights (k : ℤ) (j : ℕ) :
    ((3 : ℝ) ^ (-((k - (j : ℤ) : ℤ) : ℝ) * (3 / 4))) ^ 2 *
        ((3 : ℝ) ^ (k - (j : ℤ))) ^ 2 * (3 : ℝ) ^ ((j : ℝ) / 2) =
      (3 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [← Real.rpow_intCast (3 : ℝ) (k - (j : ℤ)),
    ← Real.rpow_natCast (3 ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_natCast (3 ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  push_cast
  ring

/-- ABK Lemma C.2 for the scalar potential at order 3/4 and local exponent 2.
The right side uses the quarter-order negative gradient norm with its
parent normalization. -/
theorem exists_block_overlap_gradient_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (u : H1Function (openCubeSet Q))
      (hu : ExactOverlapIntegrable Q u.toFun) (j : ℕ),
      exactOverlapDepthTerm Q (3 / 4) 2 u.toFun hu j ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((Q.scale : ℝ) / 4) *
          cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad) := by
  obtain ⟨A, hA, hloc⟩ := exists_block_overlap_local_fluctuation (d := d)
  let C := A * Real.sqrt (3 * (3 : ℝ) ^ d)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Q u hu j
  let D := ScalarOverlap.centersAtDepth Q j
  let R (S : TriadicCube d) := originCube d (S.scale + 1)
  let L : ℝ := (3 : ℝ) ^ (Q.scale - (j : ℤ))
  let N := cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad
  have hm : MemLp u.grad 2 (normalizedCubeMeasure Q) :=
    MemLp.of_eval u.grad_memL2_normalizedCubeMeasure
  let e := (HilbertVec.continuousLinearEquivVec d).symm.toContinuousLinearMap
  let G : CubeEuclideanLpField Q FiniteLpExponent.two := ⟨u.grad, e.comp_memLp' hm⟩
  have hshift (S : TriadicCube d) (hS : S ∈ D) :
      MemLp (fun x => u.grad (x + triadicCubeShift S)) 2 (normalizedCubeMeasure (R S)) := by
    refine MemLp.of_eval fun i => ?_
    have hi := Gagliardo.memLp_overlap_of_memLp (u.grad_memL2_normalizedCubeMeasure i) hS
    exact hi.comp_measurePreserving (block_overlap_normalizedMeasure_translate S)
  classical
  let F (S : TriadicCube d) : CubeEuclideanLpField (R S) FiniteLpExponent.two :=
    if hS : S ∈ D then ⟨fun x => u.grad (x + triadicCubeShift S), e.comp_memLp' (hshift S hS)⟩
    else ⟨0, by
      change MemLp (fun _ : Vec d => e 0) _ _
      simpa only [map_zero] using MemLp.zero'⟩
  have hf (S : TriadicCube d) (hS : S ∈ D) :
      (F S).toField = fun x => u.grad (x + triadicCubeShift S) := by
    simp only [F, dite_eq_left hS]
  let M (S : TriadicCube d) := cubeBesovNegativeVectorSeminormTwo (R S) (1 / 4) (F S).toField
  let c := ENNReal.ofReal (A * L)
  have hc : 0 ≤ A * L := by dsimp [L]; positivity
  have hh (S : TriadicCube d) (hS : S ∈ D) :
      exactOverlapLocalOscillation S 2 u.toFun (hu.overlap j S hS) ≤ c * ENNReal.ofReal (M S) := by
    have H := hloc Q S j hS u hu
    change _ ≤ ENNReal.ofReal (A * cubeScaleFactor (R S) *
      cubeBesovNegativeVectorSeminormTwo (R S) (1 / 4) (fun x => u.grad (x + triadicCubeShift S))) at H
    rw [energygood_overlap_length_eq hS, ← hf S hS] at H
    rwa [← ENNReal.ofReal_mul hc]
  have hnorm (S : TriadicCube d) (hS : S ∈ D) : 0 ≤ M S := by
    dsimp only [M]
    rw [hf S hS]
    exact cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp _ (by norm_num) _ (hshift S hS)
  have hN : 0 ≤ N := cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp Q (by norm_num) _ hm
  let E := exactOverlapDepthAverage Q 2 u.toFun hu j
  have hE : E ≤ c ^ 2 * (ENNReal.ofReal (3 * (3 : ℝ) ^ d * (3 : ℝ) ^ ((j : ℝ) / 2)) *
      ENNReal.ofReal (N ^ 2)) := by
    have hsum : D.attach.sum (fun S =>
        exactOverlapLocalOscillation S.1 (ENNReal.ofReal 2) u.toFun (hu.overlap j S.1 S.2) ^ (2 : ℝ)) ≤
        D.attach.sum (fun S => c ^ 2 * ENNReal.ofReal (M S.1 ^ 2)) := by
      apply Finset.sum_le_sum
      intro S _
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, ENNReal.rpow_two,
        ENNReal.ofReal_pow (hnorm S.1 S.2), ← mul_pow]
      exact pow_le_pow_left' (hh S.1 S.2) 2
    rw [Finset.sum_attach D (fun S => c ^ 2 * ENNReal.ofReal (M S ^ 2)), ← Finset.mul_sum] at hsum
    dsimp only [E]
    rw [exactOverlapDepthAverage_eq]
    refine (mul_le_mul_right hsum _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (block_overlap_negative_sum_le Q j G F hf) _
  let w := ENNReal.ofReal ((3 : ℝ) ^ (-((Q.scale - (j : ℤ) : ℤ) : ℝ) * (3 / 4)))
  have hw : exactOverlapDepthWeight Q (3 / 4) j = w := by
    unfold exactOverlapDepthWeight exactOverlapSourceDepth w
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : 0 < (3 : ℝ))]
    norm_num
  have hsq :
      (exactOverlapDepthTerm Q (3 / 4) 2 u.toFun hu j) ^ 2 ≤
        (ENNReal.ofReal (C * (3 : ℝ) ^ ((Q.scale : ℝ) / 4) * N)) ^ 2 := by
    rw [exactOverlapDepthTerm_eq, hw, mul_pow]
    conv_lhs => rhs; rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    rw [ inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    refine (mul_le_mul_right hE _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * (3 : ℝ) ^ d * (3 : ℝ) ^ ((j : ℝ) / 2)),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_pow (by dsimp [C]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [L, C]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * (3 : ℝ) ^ d)]
    have he := energygood_overlap_weights Q.scale j
    apply le_of_eq
    calc
      _ = (((3 : ℝ) ^ (-((Q.scale - (j : ℤ) : ℤ) : ℝ) * (3 / 4))) ^ 2 *
          ((3 : ℝ) ^ (Q.scale - (j : ℤ))) ^ 2 * (3 : ℝ) ^ ((j : ℝ) / 2)) *
          (A ^ 2 * (3 * (3 : ℝ) ^ d) * N ^ 2) := by ring
      _ = _ := by
        rw [he]
        rw [show (3 : ℝ) ^ ((Q.scale : ℝ) / 2) = ((3 : ℝ) ^ ((Q.scale : ℝ) / 4)) ^ 2 by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
          congr 1
          norm_num
          ring]
        ring
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa only [ENNReal.rpow_two] using hsq

end SpontaneousStochasticity.Energygood
