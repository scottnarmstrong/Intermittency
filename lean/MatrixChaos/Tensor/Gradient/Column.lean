module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! The covariance contraction giving the column energy of the Jacobian at the origin. -/

public section

open MeasureTheory Matrix

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- The Jacobian column energy follows from the equal-parameter isotropic covariance. -/
theorem jacobian_zero_column_energy (hd : 2 ≤ d) {s : ℝ}
    (hcov : HasCov P (fun ω => jacobian (ψ ω) 0) (isoTensor d s s)) (e : Fin d → ℝ) :
    Integrable (fun ω => (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e)) P ∧
      (∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P) =
        (2 * s) * (e ⬝ᵥ e) := by
  let G (ω : Ω) := jacobian (ψ ω) 0
  let f (j l i : Fin d) (ω : Ω) := (e j * e l) * (G ω i j * G ω i l)
  have he (ω : Ω) : (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e) = ∑ j, ∑ l, ∑ i, f j l i ω := by
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
      dsimp only [f]
      ring
  have hf (j l i : Fin d) : Integrable (f j l i) P :=
    ((hcov.1 i j).1.integrable_mul (hcov.1 i l).1).const_mul (e j * e l)
  have hil (j l : Fin d) : Integrable (fun ω => ∑ i, f j l i ω) P :=
    integrable_finsetSum _ fun i _ => hf j l i
  have hj (j : Fin d) : Integrable (fun ω => ∑ l, ∑ i, f j l i ω) P :=
    integrable_finsetSum _ fun l _ => hil j l
  refine ⟨?_, ?_⟩
  · change Integrable (fun ω => (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e)) P
    simp only [he]
    exact integrable_finsetSum Finset.univ (fun j _ => hj j)
  change (∫ ω, (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e) ∂P) = _
  simp only [he, integral_finsetSum _ (fun j _ => hj j), integral_finsetSum _ (fun l _ => hil _ l),
    integral_finsetSum _ (fun i _ => hf _ _ i)]
  have hi (j l i : Fin d) :
      ∫ ω, f j l i ω ∂P = (e j * e l) * isoTensor d s s i j i l := by
    rw [show (∫ ω, f j l i ω ∂P) = (e j * e l) * covTensor P G i j i l from integral_const_mul _ _,
      hcov.2]
  simp_rw [hi, ← Finset.mul_sum, sum_isoTensor_ijil hd]
  simp only [tensorC, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end MatrixChaos.Tensor
