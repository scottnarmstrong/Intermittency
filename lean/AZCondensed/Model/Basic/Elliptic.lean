module

public import Algsuperdiff.Section3.Cutoff.Limit

/-!
# The cutoff field is uniformly elliptic on bounded sets

Section 1.2: `a_m = ν I + k_m`, with `k_m = 0` on the exceptional set (the complement of ABK's
`LowerTailGood`). The entries are bounded on bounded sets and, the symmetric part being `ν I`,
`ζ · a_m ζ ≥ ν |ζ|²`.

Adapted from `AnomalousScaling/Model/Basic/Elliptic.lean`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Model

variable {d : ℕ}

/-- A continuous field with skew part `a - ν I`, `ν > 0`, is uniformly elliptic on bounded
sets. -/
private theorem elliptic_of_continuous_skew {ν : ℝ} (hν : 0 < ν) {a : Vec d → Mat d}
    (hcont : ∀ i j, Continuous fun x => a x i j)
    (hskew : ∀ x i j, a x j i - ν * (1 : Mat d) j i = -(a x i j - ν * (1 : Mat d) i j))
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) ∧
      ∃ lam > 0, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  refine ⟨fun i j => ?_, ν, hν, ae_of_all _ fun x ζ => le_of_eq ?_⟩
  · obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn (hcont i j).continuousOn
    exact MemLp.of_bound (hcont i j).aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  · set k : Fin d → Fin d → ℝ := fun i j => a x i j - ν * (1 : Mat d) i j with hk
    have hzero : ∑ i, ∑ j, ζ i * (k i j * ζ j) = 0 := by
      have hneg : ∑ i, ∑ j, ζ i * (k i j * ζ j) = -∑ i, ∑ j, ζ i * (k i j * ζ j) := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have h : k j i = -k i j := hskew x i j
        rw [h]
        ring
      linarith only [hneg]
    have ha : ∀ i j, a x i j = ν * (1 : Mat d) i j + k i j := fun i j => by
      simp only [hk]
      ring
    have hrow : ∀ i, ζ i * ∑ j, a x i j * ζ j =
        ν * (ζ i * ζ i) + ∑ j, ζ i * (k i j * ζ j) := by
      intro i
      simp only [ha, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp only [vecNormSq, vecDot, matVecMul, hrow, Finset.sum_add_distrib, hzero, add_zero,
      Finset.mul_sum]

open scoped Classical in
/-- The cutoff field of Section 1.2 is uniformly elliptic on every bounded set when `ν > 0`. -/
theorem coeffField_isUniformlyElliptic {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    (∀ i j, MemLp (fun x ↦ (if h : Cutoff.LowerTailGood ω then
          Cutoff.coefficientCutoff ν m ⟨ω, h⟩
        else RegCoeffField.constRegCoeffField (ν • (1 : Mat d))) x i j) ⊤
        (volume.restrict U)) ∧
      ∃ lam > 0, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul ((if h : Cutoff.LowerTailGood ω then
            Cutoff.coefficientCutoff ν m ⟨ω, h⟩
          else RegCoeffField.constRegCoeffField (ν • (1 : Mat d))) x) ζ) := by
  refine elliptic_of_continuous_skew hν (fun i j => ?_) (fun x i j => ?_) hU
  · split_ifs with h
    · simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply]
      exact continuous_const.add (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j)
    · exact continuous_const
  · split_ifs with h
    · have hk : Cutoff.cutoff m ⟨ω, h⟩ x j i = -Cutoff.cutoff m ⟨ω, h⟩ x i j :=
        congrFun (congrFun (Cutoff.cutoff_skew m ⟨ω, h⟩ x) i) j
      simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, add_sub_cancel_left, hk]
    · simp only [RegCoeffField.constRegCoeffField_apply, Matrix.smul_apply, smul_eq_mul,
        sub_self, neg_zero]

end AZCondensed.Model
