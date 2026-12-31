module

public import MatrixChaos.Energy.Bands.Norms
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.tensorAExp
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Energy.Bands.Step
import MatrixChaos.Frozen.hasLaw_log_norm_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The exact growth rate of the column moments bounds the matrix moment at a single point. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β q : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private noncomputable def bandsColumn (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  euclidNorm (A *ᵥ Pi.single i 1)

private theorem bandsColumn_eq (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    bandsColumn A j = Real.sqrt (∑ i, A i j ^ 2) := by
  have h : A *ᵥ Pi.single j (1 : ℝ) = fun i => A i j := by
    ext i
    simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  simp only [bandsColumn, h, euclidNorm, dotProduct, ← sq]

private theorem bandsColumn_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    0 ≤ bandsColumn A i := Real.sqrt_nonneg _

private theorem bands_frobNorm_le_columns (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A ≤ ∑ i, bandsColumn A i := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (Finset.sum_nonneg fun i _ => bandsColumn_nonneg A i) ?_
  calc
    frobNorm A ^ 2 = ∑ i, bandsColumn A i ^ 2 := by
      rw [frobNorm_sq_eq_sum_entries, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [bandsColumn_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ (∑ i, bandsColumn A i) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => bandsColumn_nonneg A i

/-- The powered Frobenius moment at one point is dominated by the sum of the
powered column moments. -/
theorem bandsLp_point_rpow_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    eLpNorm' (fun ω => ENNReal.ofReal (frobNorm (E t ω x))) q P ^ min 1 q ≤
      ENNReal.ofReal (d * Real.exp ((β ^ 2 * tensorAExp d σS2 σΩ2 q / q) * t) ^ min 1 q) := by
  have hm0 : 0 ≤ min 1 q := le_min zero_le_one hq.le
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h =>
    hS.ne' (congrArg Prod.fst h)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  obtain ⟨hG, hGx⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk hk0 hX β x
  let f (i : Fin d) (ω : Ω) := ENNReal.ofReal (bandsColumn (sepChaos hX β t x ω) i)
  have hm (i : Fin d) : Measurable (f i) := by
    have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => bandsColumn A i) := by
      simp only [bandsColumn_eq]
      exact (continuous_finsetSum _ fun j _ => ((continuous_apply i).comp (continuous_apply j)).pow 2).sqrt
    exact (ENNReal.continuous_ofReal.comp hc).measurable.comp (sepChaos hX β t x).measurable
  let a := β ^ 2 * tensorAExp d σS2 σΩ2 q
  have hcol (i : Fin d) : eLpNorm' (f i) q P ≤ ENNReal.ofReal (Real.exp ((a / q) * t)) := by
    have he : Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp [dotProduct, Pi.single_apply]
    have h := (hasLaw_log_norm_leftBrownian hd hS.le hΩ hne hG β he t).2 q
    apply (bandsLp_le_iff hq _ _).2
    have hexp : ((a / q) * (t : ℝ)) * q = a * (t : ℝ) := by
      field_simp [hq.ne']
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hq.le, ← Real.exp_mul, hexp]
    have hpow (ω : Ω) : f i ω ^ q =
        ENNReal.ofReal (euclidNorm (leftBrownian hG β t ω *ᵥ Pi.single i 1) ^ q) := by
      unfold f
      rw [ENNReal.ofReal_rpow_of_nonneg (bandsColumn_nonneg _ _) hq.le, hGx t]
      rfl
    simp_rw [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal h.1
      (ae_of_all _ fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _), h.2]
  calc
    _ ≤ eLpNorm' (∑ i : Fin d, f i) q P ^ min 1 q := by
      apply ENNReal.rpow_le_rpow _ hm0
      apply bandsLp_mono hq.le
      filter_upwards [hE.2 t x] with ω hw
      change E t ω x = sepChaos hX β t x ω at hw
      rw [hw, Finset.sum_apply]
      exact (ENNReal.ofReal_le_ofReal (bands_frobNorm_le_columns _)).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun i _ => bandsColumn_nonneg _ i)
    _ ≤ ∑ i : Fin d, eLpNorm' (f i) q P ^ min 1 q :=
      bandsLp_sum_rpow_le hq _ f (fun i _ => hm i)
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hcol i) hm0).trans_eq ?_
      simp_rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hm0]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (Real.exp_nonneg _) _)]
      simp [Finset.sum_const, nsmul_eq_mul, a]

/-- At one point the Frobenius norm is dominated by the sum of the (d) column lengths. -/
theorem bandsLp_point_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hq : 1 ≤ q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    eLpNorm' (fun ω => ENNReal.ofReal (frobNorm (E t ω x))) q P ≤
      ENNReal.ofReal (d * Real.exp ((β ^ 2 * tensorAExp d σS2 σΩ2 q / q) * t)) := by
  simpa only [min_eq_left hq, ENNReal.rpow_one, Real.rpow_one] using
    bandsLp_point_rpow_le hd hS hΩ (zero_lt_one.trans_le hq) hX hk hk0 hE t x

end MatrixChaos.Energy
