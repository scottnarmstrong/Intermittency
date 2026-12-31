module

public import IntermittentField.Signed.Ninth.Field
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# `Φ ↦ ⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩` is a continuous linear functional

`sections/07-inviscid.tex:290-296`. Every entry of the field `cnlim_F` is integrable (`cnlim_integrable_F`
with the test function `1`), hence a distribution (`Distribution.ofFun`), and the pairing `cnlim_L` is the sum
of the entries applied to the entries of `Φ`: it is linear and continuous for every realization.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- The entries of the field `cnlim_F` are integrable. -/
theorem cnlim_integrable_entry [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (i j : Fin d) : Integrable (fun x ↦ cnlim_F e ν ω x i j) := by
  simpa using cnlim_integrable_F e ν ω i j (Ψ := fun _ ↦ 1) continuous_const

/-- The entry `(i, j)` of `cnlim_F` as a distribution. -/
noncomputable def cnlim_dist [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (i j : Fin d) : Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  Distribution.ofFun ⊤ (fun x ↦ cnlim_F e ν ω x i j) volume ⊤

/-- `cnlim_L` is the sum of the entry pairings. -/
theorem cnlim_L_eq_integral [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (Φ : CnTest d) : cnlim_L e ν ω Φ = ∑ i, ∑ j, ∫ x, Φ i j x * cnlim_F e ν ω x i j := by
  have hi i j : Integrable (fun x ↦ Φ i j x * cnlim_F e ν ω x i j) :=
    cnlim_integrable_F e ν ω i j (Φ i j).continuous
  have h0 : cnlim_L e ν ω Φ = ∫ x, ∑ i, ∑ j, Φ i j x * cnlim_F e ν ω x i j := by
    unfold cnlim_L MatrixChaos.funPairing
    simp only [MatrixChaos.frob_eq_sum_entries, MatrixChaos.testMatrix, Matrix.of_apply]
    rfl
  rw [h0, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]

/-- `cnlim_L` is the sum of the entry distributions applied to the entries of `Φ`. -/
theorem cnlim_L_eq_dist [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (Φ : CnTest d) : cnlim_L e ν ω Φ = ∑ i, ∑ j, cnlim_dist e ν ω i j (Φ i j) := by
  rw [cnlim_L_eq_integral]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cnlim_dist, Distribution.ofFun_apply ((cnlim_integrable_entry e ν ω i j).locallyIntegrable.locallyIntegrableOn _)]
  rfl

/-- **Linearity** of `Φ ↦ ⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩` for every realization. -/
theorem cnlim_isLinearMap_L [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    IsLinearMap ℝ (cnlim_L e ν ω) := by
  refine ⟨fun Φ Ψ ↦ ?_, fun c Φ ↦ ?_⟩
  · simp only [cnlim_L_eq_dist, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (cnlim_dist e ν ω i j).map_add (Φ i j) (Ψ i j)
  · simp only [cnlim_L_eq_dist, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (cnlim_dist e ν ω i j).map_smul c (Φ i j)

/-- **Continuity** of `Φ ↦ ⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩` for every realization. -/
theorem cnlim_continuous_L [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    Continuous (cnlim_L e ν ω) := by
  have : cnlim_L e ν ω = fun Φ ↦ ∑ i, ∑ j, cnlim_dist e ν ω i j (Φ i j) := funext (cnlim_L_eq_dist e ν ω)
  rw [this]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (cnlim_dist e ν ω i j).continuous.comp ((continuous_apply j).comp (continuous_apply i))

end IntermittentField
