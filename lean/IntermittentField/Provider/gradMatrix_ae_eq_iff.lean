module

public import IntermittentField.Frozen.Defs.gradMatrix
import AnomalousScaling.Model.BlockLinear.Linearity

/-! Proof of the theorem `IntermittentField.gradMatrix_ae_eq_iff` (`sections/01-statements.tex:36`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem gradMatrix_ae_eq_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    (J : Vec d → Mat d) :
    J =ᵐ[volume.restrict (cube 0 m)] gradMatrix hν m ω ↔
      ∀ ξ, ∀ᵐ x ∂volume.restrict (cube 0 m), matVecMul (J x) ξ =
        solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
          (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 x := by
  set U := cube (0 : Vec d) m
  set hU := cube_isDomain (0 : Vec d) m
  set a := coeffField ν m ω
  set ha := coeffField_isUniformlyElliptic hν m ω hU.2.1
  set sol := solutionZeroTrace U hU a ha
  let G : Vec d → VectorL2 U := fun ξ ↦
    hilbertVectorL2ToVectorL2 (DivergenceFormProcess.Form.ZeroTraceSobolev.gradient (sol ξ 0))
  have hG0 : sol 0 0 = 0 := by
    have h := Model.solutionZeroTrace_smul_add hU ha 1 0 0 0 0
    simp only [one_smul, add_zero, smul_zero] at h
    exact (left_eq_add.1 h)
  have hlin (s : Finset (Fin d)) (c : Fin d → ℝ) :
      G (∑ k ∈ s, c k • Pi.single k 1) = ∑ k ∈ s, c k • G (Pi.single k 1) := by
    induction s using Finset.induction_on with
    | empty => simp [G, hG0]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      have h : sol (c k • Pi.single k 1 + ∑ k ∈ s, c k • Pi.single k 1) 0 =
          c k • sol (Pi.single k 1) 0 + sol (∑ k ∈ s, c k • Pi.single k 1) 0 := by
        have h := Model.solutionZeroTrace_smul_add hU ha (c k) (Pi.single k 1)
          (∑ k ∈ s, c k • Pi.single k 1) 0 0
        rwa [smul_zero, add_zero] at h
      simp only [G, h, map_add, map_smul]
  have hcoe (s : Finset (Fin d)) (f : Fin d → VectorL2 U) (c : Fin d → ℝ) :
      ⇑(∑ k ∈ s, c k • f k) =ᵐ[volume.restrict U] fun x ↦ ∑ k ∈ s, c k • f k x := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      simpa using hx
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (c k • f k) (∑ k ∈ s, c k • f k), Lp.coeFn_smul (c k) (f k),
        ih] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
      rfl
  have key (ξ : Vec d) : ∀ᵐ x ∂volume.restrict U,
      matVecMul (gradMatrix hν m ω x) ξ = solutionGrad U hU a ha ξ 0 x := by
    have hGξ : G ξ = ∑ k, ξ k • G (Pi.single k 1) := by
      conv_lhs => rw [pi_eq_sum_univ' ξ]
      exact hlin _ _
    filter_upwards [hcoe Finset.univ (fun k ↦ G (Pi.single k 1)) ξ] with x hx
    change _ = ξ + G ξ x
    rw [hGξ, hx]
    funext i
    simp only [matVecMul, gradMatrix, solutionGrad, Matrix.of_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [G, sol, mul_comm]
    rfl
  constructor
  · intro hJ ξ
    filter_upwards [hJ, key ξ] with x h1 h2
    rw [h1, h2]
  · intro h
    have hall : ∀ᵐ x ∂volume.restrict U, ∀ k : Fin d,
        matVecMul (J x) (Pi.single k 1) = matVecMul (gradMatrix hν m ω x) (Pi.single k 1) :=
      ae_all_iff.2 fun k ↦ by
        filter_upwards [h (Pi.single k 1), key (Pi.single k 1)] with x h1 h2
        rw [h1, h2]
    filter_upwards [hall] with x hx
    ext i k
    simpa [matVecMul, Pi.single_apply] using congrFun (hx k) i

end IntermittentField.Provider
