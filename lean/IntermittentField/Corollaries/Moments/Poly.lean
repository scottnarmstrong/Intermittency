module

public import AnomalousScaling.Model.Core.Rotation
public import MatrixChaos.Frozen.Defs.euclidNorm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Test functions of the moment corollary (`06:131`)

For a unit vector `e` and exponents `p, q ≥ 0`, `momP e p x = ∏ᵢ |(xᵢ).1 e|^{pᵢ}` and
`momQ e q x = max (∏ᵢ (e · (xᵢ).2 e)^{qᵢ}) 0` are continuous on `Fin k → Mat d × Mat d` and
bounded by `Cg (1 + ‖x‖^s)` (the norm is the elementwise one). -/

public section

open Homogenization Filter Topology
open scoped Matrix.Norms.Elementwise

namespace IntermittentField.Corollaries.Moments

variable {d k : ℕ}

/-- `∏ᵢ |(xᵢ).1 e|^{pᵢ}`. -/
@[expose] noncomputable def momP (e : Vec d) (p : Fin k → ℝ) (x : Fin k → Mat d × Mat d) : ℝ :=
  ∏ i, Book.Ch02.vecNorm (matVecMul (x i).1 e) ^ p i

/-- `∏ᵢ (e · (xᵢ).2 e)^{qᵢ}`, clipped below at `0`. -/
@[expose] noncomputable def momQ (e : Vec d) (q : Fin k → ℝ) (x : Fin k → Mat d × Mat d) : ℝ :=
  max (∏ i, vecDot e (matVecMul (x i).2 e) ^ q i) 0

private theorem exists_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ C, 0 ≤ C ∧ Continuous f ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
  let g := LinearMap.toContinuousLinearMap f
  exact ⟨‖g‖, norm_nonneg _, g.continuous, g.le_opNorm⟩

private def linVec (e : Vec d) : Mat d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun A := WithLp.toLp 2 (matVecMul A e)
  map_add' A B := by ext i; simp [matVecMul, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by ext i; simp [matVecMul, Finset.mul_sum, mul_assoc]

private def linDot (e : Vec d) : Mat d →ₗ[ℝ] ℝ where
  toFun A := vecDot e (matVecMul A e)
  map_add' A B := by simp [vecDot, matVecMul, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem exists_bound_vec (e : Vec d) :
    ∃ C, 0 ≤ C ∧ Continuous (fun A : Mat d ↦ Book.Ch02.vecNorm (matVecMul A e)) ∧
      ∀ A, Book.Ch02.vecNorm (matVecMul A e) ≤ C * ‖A‖ := by
  obtain ⟨C, hC, hc, hb⟩ := exists_bound (linVec e)
  exact ⟨C, hC, continuous_norm.comp hc, hb⟩

private theorem exists_bound_dot (e : Vec d) :
    ∃ C, 0 ≤ C ∧ Continuous (fun A : Mat d ↦ vecDot e (matVecMul A e)) ∧
      ∀ A, |vecDot e (matVecMul A e)| ≤ C * ‖A‖ := by
  obtain ⟨C, hC, hc, hb⟩ := exists_bound (linDot e)
  exact ⟨C, hC, hc, hb⟩

private theorem prod_rpow_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (r : ι → ℝ) (C t : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hC : 0 ≤ C) (ht : 0 ≤ t) (hr : ∀ i, 0 ≤ r i) (hle : ∀ i, a i ≤ C * t) :
    ∏ i ∈ s, a i ^ r i ≤ C ^ (∑ i ∈ s, r i) * t ^ (∑ i ∈ s, r i) := by
  rw [← Real.mul_rpow hC ht, Real.rpow_sum_of_nonneg (mul_nonneg hC ht) fun i _ ↦ hr i]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (ha i) _) fun i _ ↦
    Real.rpow_le_rpow (ha i) (hle i) (hr i)

private theorem norm_le_pi {x : Fin k → Mat d × Mat d} (i : Fin k) :
    ‖(x i).1‖ ≤ ‖x‖ ∧ ‖(x i).2‖ ≤ ‖x‖ :=
  ⟨(norm_fst_le _).trans (norm_le_pi_norm x i), (norm_snd_le _).trans (norm_le_pi_norm x i)⟩

theorem momP_nonneg (e : Vec d) (p : Fin k → ℝ) (x : Fin k → Mat d × Mat d) : 0 ≤ momP e p x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _

theorem momQ_nonneg (e : Vec d) (q : Fin k → ℝ) (x : Fin k → Mat d × Mat d) : 0 ≤ momQ e q x :=
  le_max_right _ _

theorem continuous_momP (e : Vec d) {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Continuous (momP e p : (Fin k → Mat d × Mat d) → ℝ) := by
  obtain ⟨-, -, hc, -⟩ := exists_bound_vec e
  refine continuous_finsetProd _ fun i _ ↦ (hc.comp ?_).rpow_const fun _ ↦ Or.inr (hp i)
  exact continuous_fst.comp (continuous_apply i)

theorem continuous_momQ (e : Vec d) {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) :
    Continuous (momQ e q : (Fin k → Mat d × Mat d) → ℝ) := by
  obtain ⟨-, -, hc, -⟩ := exists_bound_dot e
  refine (continuous_finsetProd _ fun i _ ↦ (hc.comp ?_).rpow_const fun _ ↦ Or.inr (hq i)).max
    continuous_const
  exact continuous_snd.comp (continuous_apply i)

theorem momP_growth (e : Vec d) {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∃ Cg s : ℝ, 0 ≤ Cg ∧ 0 ≤ s ∧ ∀ x : Fin k → Mat d × Mat d, |momP e p x| ≤ Cg * (1 + ‖x‖ ^ s) := by
  obtain ⟨C, hC, -, hb⟩ := exists_bound_vec e
  refine ⟨C ^ (∑ i, p i), ∑ i, p i, Real.rpow_nonneg hC _, Finset.sum_nonneg fun i _ ↦ hp i, fun x ↦ ?_⟩
  rw [abs_of_nonneg (momP_nonneg e p x)]
  refine (prod_rpow_le _ _ p C ‖x‖ (fun _ ↦ Book.Ch02.vecNorm_nonneg _) hC (norm_nonneg _) hp
    fun i ↦ (hb _).trans (mul_le_mul_of_nonneg_left (norm_le_pi i).1 hC)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hC _)

theorem momQ_growth (e : Vec d) {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) :
    ∃ Cg s : ℝ, 0 ≤ Cg ∧ 0 ≤ s ∧ ∀ x : Fin k → Mat d × Mat d, |momQ e q x| ≤ Cg * (1 + ‖x‖ ^ s) := by
  obtain ⟨C, hC, -, hb⟩ := exists_bound_dot e
  refine ⟨C ^ (∑ i, q i), ∑ i, q i, Real.rpow_nonneg hC _, Finset.sum_nonneg fun i _ ↦ hq i, fun x ↦ ?_⟩
  rw [abs_of_nonneg (momQ_nonneg e q x), momQ]
  refine max_le ?_ (by positivity)
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    Real.abs_rpow_le_abs_rpow _ _).trans ?_
  refine (prod_rpow_le _ _ q C ‖x‖ (fun _ ↦ abs_nonneg _) hC (norm_nonneg _) hq
    fun i ↦ (hb _).trans (mul_le_mul_of_nonneg_left (norm_le_pi i).2 hC)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hC _)

end IntermittentField.Corollaries.Moments
