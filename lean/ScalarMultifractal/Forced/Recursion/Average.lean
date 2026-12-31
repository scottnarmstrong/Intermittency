module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import ScalarMultifractal.Forced.Recursion.Contraction
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.ShellFields
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Genealogy.Descent.Startup
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Forced.Resolvent.Bounds
import ScalarMultifractal.WeightedRecursion.Main

/-! # Good and bad leaves in the fractional moment (Proposition 13.6(c))

Source: `sections/14-forced.tex:255`. The average of `y_P^q` over the leaves is at most the
contribution of the good leaves plus, by Hölder's inequality, `v^{1-q} y_{I₀}^q` with `v` the volume
fraction of the bad ones, and `y_{I₀} ≤ |I₀|⁻¹ (4λ)⁻¹ ‖f‖₂²` by the energy identity. The last part
is the power of three in the rate. -/

public section

open MeasureTheory Homogenization
open AnomalousScaling IntermittentField
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

private theorem ofReal_cellAvg {S : Set (Fin d → ℤ)} (hS : S.Finite) {f : (Fin d → ℤ) → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (cellAvg S fun i ↦ f i) = (∑ i ∈ hS.toFinset, ENNReal.ofReal (f i)) /
      (hS.toFinset.card : ℝ≥0∞) := by
  rw [quenched_cellAvg_eq hS, Set.ncard_eq_toFinset_card S hS]
  rcases hS.toFinset.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 h.card_pos),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i,
      ENNReal.ofReal_natCast]

open Classical in
/-- The average of `y^q` is at most the part of the good indices plus `v^{1-q} (⨍ y)^q`, `v` the
fraction of the bad ones. -/
theorem average_le_good_add_bad {S : Set (Fin d → ℤ)} (hS : S.Finite) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (G : (Fin d → ℤ) → Prop) {y : (Fin d → ℤ) → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ENNReal.ofReal (cellAvg S fun i ↦ y i ^ q) ≤ ENNReal.ofReal (cellAvg S fun i ↦
      if G i then y i ^ q else 0) +
      ENNReal.ofReal (cellAvg S fun i ↦ if G i then 0 else 1) ^ (1 - q) *
        ENNReal.ofReal (cellAvg S fun i ↦ y i) ^ q := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hsplit : (cellAvg S fun i ↦ y i ^ q) =
      (cellAvg S fun i ↦ if G i then y i ^ q else 0) + cellAvg S fun i ↦
        if G i then 0 else y i ^ q := by
    rw [← gndesc_cellAvg_add hS]
    exact congrArg (cellAvg S) (funext fun i ↦ by split_ifs <;> simp)
  rw [hsplit]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  rw [ofReal_cellAvg hS (f := fun i ↦ if G i then 0 else y i ^ q) fun i ↦
    ite_nonneg le_rfl (Real.rpow_nonneg (hy i) q),
    ofReal_cellAvg hS (f := fun i ↦ if G i then 0 else 1) fun i ↦ ite_nonneg le_rfl zero_le_one,
    ofReal_cellAvg hS hy]
  refine le_of_eq_of_le ?_ (Dimension.Upper.average_rpow_mul_rpow_le hS.toFinset
    (fun i ↦ ENNReal.ofReal (if G i then 0 else 1)) (fun i ↦ ENNReal.ofReal (y i)) h1q.le hq.1.le
      (sub_add_cancel 1 q))
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos h1q, zero_mul]
  · rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, ENNReal.ofReal_rpow_of_nonneg (hy i) hq.1.le]

/-- `y_{x + □_k}` is the average of the `y_Q` over the cells `Q` of the scale `n ≤ k`. -/
theorem cellDissipation_eq_cellAvg (ν : ℝ)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (x : Vec d)
    {n k : ℤ} (h : n ≤ k) : cellDissipation ν g (cube x k) =
      cellAvg (cellIndex d n k) fun y ↦ cellDissipation ν g (cube (x + latticePt n y) n) :=
  volumeAverage_cube_eq_cellAvg h x (integrable_dissipationDensity ν g).integrableOn

/-- `y_{x + □_k} ≤ |□_k|⁻¹ (4λ)⁻¹ ‖f‖₂²`, by the energy identity. -/
theorem cellDissipation_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v})
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) (x : Vec d) (k : ℤ) :
    cellDissipation ν.1 u.2 (cube x k) ≤ (cubeVolume (originCube d k))⁻¹ *
      ((4 * lam)⁻¹ * ‖f‖ ^ 2) := by
  have h (v : EuclideanSpace ℝ (Fin d)) : vecNormSq (WithLp.ofLp v) = ‖v‖ ^ 2 :=
    (Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq _).symm
  have he : ∫ p, ν.1 * vecNormSq (WithLp.ofLp (u.2 p)) = ν.1 * ‖u.2‖ ^ 2 := by
    rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine congrArg _ (integral_congr_ae (.of_forall fun p ↦ ?_))
    exact (h _).trans (real_inner_self_eq_norm_sq _).symm
  rw [cellDissipation, volumeAverage, volume_cube]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (volume_cube x k ▸ ENNReal.toReal_nonneg))
  refine le_trans ?_ (viscousResolvent_bounds hd hγ j ν hlam f u hu).2.1
  rw [← he]
  exact setIntegral_le_integral (integrable_dissipationDensity ν.1 u.2)
    (.of_forall fun p ↦ mul_nonneg ν.2.le (vecNormSq_nonneg _))

/-- `e^{-w(K-2)} ≤ 3^{β(2+2T)} 3^{-βN}` for `N = 2 + K T`, if `β T log 3 ≤ w`. -/
theorem exp_pow_le_rate {β w : ℝ} {T K : ℕ} (hK : 2 ≤ K) (h : β * T * Real.log 3 ≤ w) :
    Real.exp (-w) ^ (K - 2) ≤ (3 : ℝ) ^ (β * (2 + 2 * T)) *
      (3 : ℝ) ^ (-(β * ((2 + K * T : ℤ) : ℝ))) := by
  have h₁ : Real.exp (-w) ≤ (3 : ℝ) ^ (-(β * T)) := by
    rw [Real.rpow_def_of_pos three_pos]
    exact Real.exp_le_exp.2 (by linarith only [h])
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h₁ _).trans_eq ?_
  rw [← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos, Nat.cast_sub hK]
  push_cast
  ring_nf

end ScalarMultifractal.Forced
