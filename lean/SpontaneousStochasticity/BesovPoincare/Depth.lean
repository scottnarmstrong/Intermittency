module

public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualNegativeBesov
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds

/-!
# Running-scale negative Besov depth energies

Summing the coordinate energies at exponent two gives the Euclidean square
of the block average. The running-scale vector energy in the dependency uses
the sup norm on `Vec d`; the two energies are comparable by dimension.
-/

public section

namespace SpontaneousStochasticity.BesovPoincare

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem desc_scale_eq_depth (Q : Homogenization.TriadicCube d) (k : ℕ) :
    descendantsAtScale Q (Q.scale - (k : ℤ)) = descendantsAtDepth Q k := by
  rw [descendantsAtScale, dite_eq_left (by omega), show (Q.scale - (Q.scale - (k : ℤ))).toNat = k by omega]

private theorem coordinate_depth_sum (Q : Homogenization.TriadicCube d)
    (s : FractionalOrder) (F : CubeEuclideanLpField Q FiniteLpExponent.two) (k : ℕ) :
    (∑ i, cubeEuclideanNegativeBesovScalarDepthEnergy Q s FiniteLpExponent.two F i k) =
      ENNReal.ofReal ((3 : ℝ) ^ (s.1 * 2 * ((Q.scale - (k : ℤ) : ℤ) : ℝ)) *
        cubeBesovNegativeVectorDepthAverage Q F.toField k) := by
  classical
  have hc : (0 : ℝ) < ((descendantsAtDepth Q k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (descendantsAtDepth_nonempty Q k)
  simp only [cubeEuclideanNegativeBesovScalarDepthEnergy, FiniteLpExponent.two_exponent,
    ENNReal.toReal_ofNat, desc_scale_eq_depth, ← Finset.mul_sum]
  rw [Finset.sum_comm, cubeBesovNegativeVectorDepthAverage, descendantsAverage,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun R _ => vecNormSq_nonneg _)]
  rw [mul_assoc]
  congr 2
  rw [Finset.sum_attach (descendantsAtScale Q (Q.scale - (k : ℤ)))
    (fun R => ∑ i : Fin d, (ENNReal.ofReal |cubeAverage R (fun x => F.toField x i)|) ^ (2 : ℝ)),
    desc_scale_eq_depth]
  apply Finset.sum_congr rfl
  intro R _
  simp only [vecNormSq, vecDot, cubeAverageVec, ← pow_two]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]

/-- At each depth, the Euclidean running-scale energy is the sum of the
coordinate energies. Multiplication by the squared parent normalization
gives the square used in the real depth supremum. -/
theorem besov_negative_depth_sq_eq_running (Q : Homogenization.TriadicCube d)
    (s : FractionalOrder) (F : CubeEuclideanLpField Q FiniteLpExponent.two) (k : ℕ) :
    ENNReal.ofReal ((cubeBesovNegativeVectorDepthSeminorm Q s.1 F.toField k) ^ 2) =
      ENNReal.ofReal ((3 : ℝ) ^ (-2 * s.1 * (Q.scale : ℝ))) *
        ∑ i, cubeEuclideanNegativeBesovScalarDepthEnergy Q s FiniteLpExponent.two F i k := by
  rw [coordinate_depth_sum, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  unfold cubeBesovNegativeVectorDepthSeminorm
  rw [Real.rpow_eq_pow, mul_pow, Real.sq_sqrt (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  congr 3
  push_cast
  ring

private theorem finite_depth_sq_eq (Q : Homogenization.TriadicCube d)
    (s : FractionalOrder) (F : CubeEuclideanLpField Q FiniteLpExponent.two) (N : ℕ) :
    ENNReal.ofReal ((cubeBesovNegativeVectorPartialSeminormTwo Q s.1 N F.toField) ^ 2) =
      ∑ k ∈ Finset.range (N + 1),
        ENNReal.ofReal ((cubeBesovNegativeVectorDepthSeminorm Q s.1 F.toField k) ^ 2) := by
  rw [cubeBesovNegativeVectorPartialSeminormTwo,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]

/-- The supremum over finite cutoffs retains all depths. This identity
relates its square to the running-scale series, including the parent factor. -/
theorem besov_negative_seminorm_sq_eq_running_tsum (Q : Homogenization.TriadicCube d)
    (s : FractionalOrder) (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    ENNReal.ofReal ((cubeBesovNegativeVectorSeminormTwo Q s.1 F.toField) ^ 2) =
      ENNReal.ofReal ((3 : ℝ) ^ (-2 * s.1 * (Q.scale : ℝ))) *
        ∑' k : ℕ, ∑ i, cubeEuclideanNegativeBesovScalarDepthEnergy Q s FiniteLpExponent.two F i k := by
  rw [← ENNReal.tsum_mul_left]
  simp_rw [← besov_negative_depth_sq_eq_running]
  rw [ENNReal.tsum_eq_iSup_nat' (Filter.tendsto_add_atTop_nat 1)]
  simp_rw [← finite_depth_sq_eq Q s F]
  have hF : MemLp F.toField 2 (normalizedCubeMeasure Q) := by
    apply MemLp.of_eval
    intro i
    simpa only [FiniteLpExponent.two_exponent, HilbertVec.ofVec, PiLp.toLp_apply] using
      F.euclideanMemLp.eval_piLp i
  have hB := cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q s.2.1 F.toField hF
  have hN := cubeBesovNegativeVectorSeminormTwo_nonneg_of_bddAbove Q s.1 F.toField hB
  refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal ?_)
  · let A : ℝ≥0∞ := ⨆ N : ℕ,
      ENNReal.ofReal ((cubeBesovNegativeVectorPartialSeminormTwo Q s.1 N F.toField) ^ 2)
    change _ ≤ A
    by_cases hA : A = ∞
    · rw [hA]
      exact le_top
    have hpartial (N : ℕ) : ENNReal.ofReal
        (cubeBesovNegativeVectorPartialSeminormTwo Q s.1 N F.toField ^ 2) ≤ A :=
      le_iSup (fun n => ENNReal.ofReal
        (cubeBesovNegativeVectorPartialSeminormTwo Q s.1 n F.toField ^ 2)) N
    have hbound : cubeBesovNegativeVectorSeminormTwo Q s.1 F.toField ≤ Real.sqrt A.toReal := by
      unfold cubeBesovNegativeVectorSeminormTwo
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨N, rfl⟩
      rw [Real.le_sqrt (cubeBesovNegativeVectorPartialSeminormTwo_nonneg Q s.1 N F.toField)
        ENNReal.toReal_nonneg]
      exact (ENNReal.ofReal_le_iff_le_toReal hA).mp (hpartial N)
    change ENNReal.ofReal ((cubeBesovNegativeVectorSeminormTwo Q s.1 F.toField) ^ 2) ≤ A
    rw [ENNReal.ofReal_le_iff_le_toReal hA, ← Real.sq_sqrt (ENNReal.toReal_nonneg (a := A))]
    exact pow_le_pow_left₀ hN hbound 2
  · exact pow_le_pow_left₀ (cubeBesovNegativeVectorPartialSeminormTwo_nonneg Q s.1 N F.toField)
      (cubeBesovNegativeVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove Q s.1 F.toField hB N) 2

/-- Comparison with the dependency's running-scale vector envelope. The
dimension factor converts its block sup norm into a Euclidean square. -/
theorem besov_negative_seminorm_sq_le_running_vector (Q : Homogenization.TriadicCube d)
    (s : FractionalOrder) (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    ENNReal.ofReal ((cubeBesovNegativeVectorSeminormTwo Q s.1 F.toField) ^ 2) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-2 * s.1 * (Q.scale : ℝ))) *
        (d : ℝ≥0∞) * (cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F) ^ 2 := by
  rw [besov_negative_seminorm_sq_eq_running_tsum Q s F,
    cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy]
  have hp : (FiniteLpExponent.two.exponent.toReal)⁻¹ * (2 : ℝ) = 1 := by
    norm_num
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, hp,
    ENNReal.rpow_one, mul_assoc]
  have hdepth (k : ℕ) :
      (∑ i, cubeEuclideanNegativeBesovScalarDepthEnergy Q s FiniteLpExponent.two F i k) ≤
        (d : ℝ≥0∞) * cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F k := calc
    (∑ i, cubeEuclideanNegativeBesovScalarDepthEnergy Q s FiniteLpExponent.two F i k) ≤
        ∑ _i : Fin d, cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F k :=
      Finset.sum_le_sum fun i _ => cubeEuclideanNegativeBesovScalarDepthEnergy_le Q s _ F i k
    _ = _ := by simp
  rw [mul_assoc (ENNReal.ofReal _) (d : ℝ≥0∞), ← ENNReal.tsum_mul_left (a := (d : ℝ≥0∞))]
  exact mul_le_mul_right (ENNReal.tsum_le_tsum hdepth) _

end SpontaneousStochasticity.BesovPoincare
