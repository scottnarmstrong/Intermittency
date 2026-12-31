module

public import IntermittentField.Signed.Ninth.Negative
public import IntermittentField.Signed.Ninth.Defs
public import IntermittentField.Signed.Rep.Sub
import IntermittentField.Inviscid.Cells.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# The matrix field `𝟙_{A_*} J^ν_0 e eᵀ`: entries, integrability, differences

`sections/07-inviscid.tex:290-296`. The entry `(i, j)` of the field of `cnlim_L` is
`e_j 𝟙_{A_*} Σ_k e_k ∂_i u^ν_0[e_k]`, an `L²` function supported in `A_*`; pairings with continuous test
fields are integrable, so `cnlim_L e ν ω Φ - cnlim_L e μ ω Φ` is the pairing with the difference of fields.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- The matrix field `𝟙_{A_*} J^ν_0 e eᵀ` of `cnlim_L`, on `ℝ^d`. -/
@[expose] noncomputable def cnlim_F [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (x : EuclideanSpace ℝ (Fin d)) : Mat d :=
  Matrix.vecMulVec ((cube (0 : Vec d) (-2)).indicator (fun y ↦ gradMatrix ν.2 0 ω y *ᵥ e) (WithLp.ofLp x)) e

/-- The columns of `J^ν_0` are `L²(D)`. -/
theorem cnlim_memLp_col [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (k i : Fin d) :
    MemLp (fun y ↦ cnlim_col ν ω k y i) 2 (volume.restrict D) := by
  obtain ⟨u, w, -, -, hug, -, hae⟩ := ivneg_affine_solution ν ω (Pi.single k 1)
  exact sgrep_memLp_gradMatrix ν.2 ω k i hug hae

/-- The `i`-th component of `𝟙_{A_*} J^ν_0 e` is `𝟙_{A_*} Σ_k e_k ∂_i u^ν_0[e_k]`. -/
theorem cnlim_F_apply [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    cnlim_F e ν ω x i j = (cube (0 : Vec d) (-2)).indicator
      (fun y ↦ ∑ k, cnlim_col ν ω k y i * e k) (WithLp.ofLp x) * e j := by
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
  · simp [cnlim_F, Set.indicator_of_mem hx, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, cnlim_col]
  · simp [cnlim_F, Set.indicator_of_notMem hx, Matrix.vecMulVec_apply]

/-- `𝟙_{A_*} ∂_i u^ν_0[e_k]` times a continuous function is integrable. -/
theorem cnlim_integrable_col [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (k i : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Continuous Ψ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i) (WithLp.ofLp x)) := by
  have hA := (cube_isDomain (0 : Vec d) (-2)).1.measurableSet
  have hg : MemLp ((cube (0 : Vec d) (-2)).indicator fun y ↦ cnlim_col ν ω k y i) 2 (volume.restrict D) :=
    (cnlim_memLp_col ν ω k i).indicator hA
  have := sgrep_integrable_indicator hΨ hg
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (ivcells_cube_two_subset hx)]
  · simp [Set.indicator_of_notMem hx]

/-- Pairings of the entries of the field with continuous functions are integrable. -/
theorem cnlim_integrable_F [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (i j : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Continuous Ψ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Ψ x * cnlim_F e ν ω x i j) := by
  have e1 : ∀ x : EuclideanSpace ℝ (Fin d), Ψ x * cnlim_F e ν ω x i j =
      ∑ k, (e k * e j) * (Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i)
        (WithLp.ofLp x)) := fun x ↦ by
    rw [cnlim_F_apply]
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
    · simp only [Set.indicator_of_mem hx, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [Set.indicator_of_notMem hx]
  simp only [e1]
  exact integrable_finsetSum _ fun k _ ↦ (cnlim_integrable_col ν ω k i hΨ).const_mul _

/-- The difference of two pairings is the pairing with the difference of the fields. -/
theorem cnlim_L_sub [NeZero d] (e : Vec d) (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (Φ : CnTest d) :
    cnlim_L e ν ω Φ - cnlim_L e μ ω Φ =
      MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) (fun x ↦ cnlim_F e ν ω x - cnlim_F e μ ω x) := by
  unfold cnlim_L MatrixChaos.funPairing
  simp only [MatrixChaos.frob_eq_sum_entries, MatrixChaos.testMatrix, Matrix.of_apply]
  rw [← integral_sub]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [← Finset.sum_sub_distrib, ← mul_sub, Matrix.sub_apply]
    rfl
  · exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      cnlim_integrable_F e ν ω i j (Φ i j).continuous
  · exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      cnlim_integrable_F e μ ω i j (Φ i j).continuous

end IntermittentField
