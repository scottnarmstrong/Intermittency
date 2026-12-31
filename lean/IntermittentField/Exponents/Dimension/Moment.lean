module

public import IntermittentField.Exponents.Dimension.Cover
public import IntermittentField.Exponents.Dimension.Sphere
public import IntermittentField.Frozen.Defs.dissipationMoment
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The second moment of the cell masses

`E ∑_{Q ∈ 𝒞_{-N}(A_*)} μ_tr(Q)^2 ≤ d^2 3^{-nd} 𝒟_2(N)`, `N = n + 2`
(`sections/08-exponents.tex:312`, (e.ex.sq) with `q = 2`): the sum over cells of `(tr m Q)^2` is
at most `d^2 3^{-nd}` times the cell average of `∫ (ξ·𝕐_Q ξ)^2 dσ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

/-- The cell `Q ∈ 𝒞_{-N}(A_*)` with centre `3^{-N} z`, `N = n + 2`. -/
abbrev cellSet (n : ℕ) (z : Fin d → ℤ) : Set (Vec d) :=
  cube (latticePt (-((n : ℤ) + 2)) z) (-((n : ℤ) + 2))

/-- The sphere average `∫ (ξ·𝕐_Q ξ)^2 dσ` of the cell `Q = cellSet n z`. -/
noncomputable abbrev cellMoment (n : ℕ) (m : VectorMeasure (Vec d) (Mat d)) (z : Fin d → ℤ) : ℝ :=
  ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
      (matVecMul (((volume (cube (latticePt (-((n : ℤ) + 2)) z) (-((n : ℤ) + 2)))).toReal)⁻¹ •
        m (cube (latticePt (-((n : ℤ) + 2)) z) (-((n : ℤ) + 2))))
        (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ (2 : ℝ) ∂sphereProb d

theorem cellMoment_nonneg (n : ℕ) (m : VectorMeasure (Vec d) (Mat d)) (z : Fin d → ℤ) :
    0 ≤ cellMoment n m z :=
  integral_nonneg fun ξ => by rw [Real.rpow_two]; positivity

theorem volume_cellSet (n : ℕ) (z : Fin d → ℤ) :
    (volume (cellSet n z)).toReal = (((3 : ℝ) ^ (n * d))⁻¹) * (9 ^ d)⁻¹ := by
  rw [cellSet, AnomalousScaling.TwoLevel.chain_volume_cube, zpow_cell, inv_pow, ← pow_mul,
    ← mul_inv]
  congr 1
  rw [add_mul, pow_add, pow_mul (3 : ℝ) 2 d]
  norm_num

/-- The sum of the squares of the cell masses `tr m (Q)`, over `𝒞_{-N}(A_*)`. -/
@[expose] noncomputable def massSq (n : ℕ) (m : VectorMeasure (Vec d) (Mat d)) : ℝ≥0∞ :=
  ∑' z : cellIndex d (-((n : ℤ) + 2)) (-2), ENNReal.ofReal (Matrix.trace (m (cellSet n z))) ^ 2

theorem measurableSet_cellSet (n : ℕ) (z : Fin d → ℤ) : MeasurableSet (cellSet n z) := by
  rw [cellSet, cube_eq_ball]; exact Metric.isOpen_ball.measurableSet

/-- The cell masses are bounded by the cell moments (Jensen on the sphere). -/
theorem massSq_le (hd : 0 < d) (n : ℕ) (m : VectorMeasure (Vec d) (Mat d))
    (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef) :
    massSq n m ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹ *
      cellAvg (cellIndex d (-((n : ℤ) + 2)) (-2)) fun y => cellMoment n m (y : Fin d → ℤ)) := by
  set S := cellIndex d (-((n : ℤ) + 2)) (-2)
  have : Finite S := (finite_cellIndex_of_le (by omega)).to_subtype
  have := Fintype.ofFinite S
  set q : ℝ := (3 : ℝ) ^ (n * d) with hq
  have hK : (Nat.card S : ℝ) = q := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow (by omega),
      show (-2 - -((n : ℤ) + 2)).toNat = n by omega, hq, mul_comm]
    push_cast; rfl
  have hq1 : (1 : ℝ) ≤ q := one_le_pow₀ (by norm_num)
  have hz : ∀ z : S, (Matrix.trace (m (cellSet n z.1))) ^ 2 ≤
      q⁻¹ ^ 2 * ((d : ℝ) ^ 2 * cellMoment n m z.1) := fun z => by
    have hv : (volume (cellSet n z.1)).toReal = q⁻¹ * (9 ^ d)⁻¹ := by
      rw [volume_cellSet]
    have hw : 0 < (volume (cellSet n z.1)).toReal := by rw [hv]; positivity
    have h := trace_sq_le hd (((volume (cellSet n z.1)).toReal)⁻¹ • m (cellSet n z.1))
    rw [Matrix.trace_smul, smul_eq_mul, mul_pow] at h
    calc (Matrix.trace (m (cellSet n z.1))) ^ 2 =
          (volume (cellSet n z.1)).toReal ^ 2 * (((volume (cellSet n z.1)).toReal)⁻¹ ^ 2 *
            (Matrix.trace (m (cellSet n z.1))) ^ 2) := by field_simp
      _ ≤ (volume (cellSet n z.1)).toReal ^ 2 * ((d : ℝ) ^ 2 * cellMoment n m z.1) := by gcongr
      _ ≤ _ := by
          have : (volume (cellSet n z.1)).toReal ≤ q⁻¹ := hv ▸ mul_le_of_le_one_right (by positivity)
            (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9)))
          have := cellMoment_nonneg n m z.1
          gcongr
  have hn : ∀ z : S, 0 ≤ (Matrix.trace (m (cellSet n z.1))) ^ 2 := fun z => sq_nonneg _
  have hcm : ∀ z : S, 0 ≤ cellMoment n m z.1 := fun z => cellMoment_nonneg n m z
  unfold massSq
  rw [tsum_fintype]
  simp_rw [← ENNReal.ofReal_pow ((hpsd _ (measurableSet_cellSet n _)).trace_nonneg) 2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hn z]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [cellAvg, finsum_eq_sum_of_fintype, hK]
  calc ∑ z : S, (Matrix.trace (m (cellSet n z.1))) ^ 2
      ≤ ∑ z : S, q⁻¹ ^ 2 * ((d : ℝ) ^ 2 * cellMoment n m z.1) := Finset.sum_le_sum fun z _ => hz z
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp

/-- The squares of the masses of the grid cells are bounded by `massSq`. -/
theorem tsum_trMass_sq_le (n : ℕ) (m : VectorMeasure (Vec d) (Mat d))
    (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hA : m (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0)
    (hfr : ∀ z ∈ cellIndex d (-((n : ℤ) + 2)) (-2), m (frontier (Metric.ball
      (latticePt (-((n : ℤ) + 2)) z) ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2))) = 0) :
    ∑' z, trMass m (hcell d n z) ^ 2 ≤ massSq n m := by
  rw [← tsum_subtype_eq_of_support_subset (s := cellIndex d (-((n : ℤ) + 2)) (-2))
    (f := fun z => trMass m (hcell d n z) ^ 2) fun z hz => by
      by_contra h
      exact hz (by simp [trMass_hcell_eq_zero hpsd h hA])]
  exact ENNReal.tsum_le_tsum fun z => pow_le_pow_left₀ zero_le (trMass_hcell_le hpsd (hfr z z.2)) 2

end IntermittentField.Dimension
