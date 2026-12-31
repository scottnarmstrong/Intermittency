module

public import MatrixChaos.Triadic.Mart.Exponential
public import MatrixChaos.Frozen.Defs.triadicE
public import MatrixChaos.Frozen.Defs.fieldFiltration
import MatrixChaos.Common.Law.NullSets
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Finite products of independent triadic Gaussian increments -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The product at scale zero consists of one normalized exponential. -/
theorem triadicE_zero (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    triadicE P X β 0 ω x = (mBeta P X β)⁻¹ • exp (β • X 0 ω x) := by
  simp [triadicE, List.range_succ]

/-- The order of multiplication is from later scales on the left to earlier scales on the right. -/
theorem triadicE_succ (hm : mBeta P X β ≠ 0) (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    triadicE P X β (n + 1) ω x =
      (mBeta P X β)⁻¹ • (exp (β • X (n + 1) ω x) * triadicE P X β n ω x) := by
  unfold triadicE
  rw [List.range_succ]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.prod_cons, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← _root_.zpow_neg_one, ← zpow_add₀ hm]
  congr 1
  omega

/-- The sigma-algebra of the next field is independent of the augmented past. -/
theorem indep_next_fieldFiltration (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (X k)) (n : ℕ) :
    Indep (MeasurableSpace.comap (X (n + 1)) inferInstance) (fieldFiltration P X hXm n) P := by
  have hd : Disjoint ({n + 1} : Set ℕ) (Set.Iic n) := by simp
  have h := indep_iSup_of_disjoint (fun k => (hXm k).comap_le) hX.indep hd
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Set.mem_Iic] at h
  apply Indep.sup_nullSets
  exact h

/-- Entrywise measurability holds whenever all the factors used in the product are measurable. -/
theorem measurable_triadicE_from_factors {A : Type*} [mA : MeasurableSpace A]
    (ω : A → Ω) (x : A → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (h : ∀ k ≤ n, Measurable (fun a => X k (ω a) (x a))) :
    Measurable (fun a => triadicE P X β n (ω a) (x a)) := by
  have hm : ∀ k ∈ (List.range (n + 1)).reverse,
      Measurable (fun a => exp (β • X k (ω a) (x a))) := fun k hk =>
    continuous_matrixExp.measurable.comp <| (h k (Nat.le_of_lt_succ (List.mem_range.1
      (List.mem_reverse.1 hk)))).const_smul β
  have hprod (l : List ℕ)
      (hl : ∀ k ∈ l, Measurable (fun a => exp (β • X k (ω a) (x a)))) :
      Measurable (fun a => (l.map fun k => exp (β • X k (ω a) (x a))).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons k l ih =>
      have h₁ := hl k (List.mem_cons_self ..)
      have h₂ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun l _ =>
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp h₁)).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp h₂))
  unfold triadicE
  exact (hprod _ hm).const_smul (mBeta P X β ^ (-((n : ℤ) + 1)))

/-- At each spatial point the product is measurable for the unaugmented field filtration. -/
theorem measurable_triadicE_past (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[⨆ k ≤ n, MeasurableSpace.comap (X k) inferInstance]
      (fun ω => triadicE P X β n ω x) := by
  refine measurable_triadicE_from_factors (mA := ⨆ k ≤ n, MeasurableSpace.comap (X k) inferInstance)
    id (fun _ => x) n ?_
  intro k hk
  let m := MeasurableSpace.comap (X k) inferInstance
  have h : Measurable[m] (fun ω => X k ω x) :=
    (measurable_pi_apply x).comp (comap_measurable (X k))
  exact h.mono (le_iSup₂ (f := fun l (_ : l ≤ n) => MeasurableSpace.comap (X l) inferInstance) k hk) le_rfl

/-- Product entries have finite moments whenever the entries of all the factors do. -/
theorem memLp_triadicE_from_factors {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (ω : A → Ω) (x : A → EuclideanSpace ℝ (Fin d)) (hm : mBeta P X β ≠ 0)
    (h : ∀ k i j (p : ℝ≥0∞), p ≠ ∞ → MemLp (fun a => exp (β • X k (ω a) (x a)) i j) p μ)
    (n : ℕ) (i j : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun a => triadicE P X β n (ω a) (x a) i j) p μ := by
  induction n generalizing i j p with
  | zero =>
    simp only [triadicE_zero, Matrix.smul_apply, smul_eq_mul]
    exact (h 0 i j p hp).const_mul _
  | succ n ih =>
    simp only [triadicE_succ hm, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    apply MemLp.const_mul
    refine memLp_finsetSum _ fun k _ => ?_
    have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
    have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    exact (h (n + 1) i k (2 * p) h2p).fun_mul (ih k j h2p)

end MatrixChaos.Triadic
