module

public import AZCondensed.Frozen.Defs.freshTensor
import AZCondensed.Model.Solution.SlopeLinearity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Proof of the theorem `ae_eq_freshTensor_iff`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

open scoped ENNReal Pointwise Matrix.Norms.Elementwise BigOperators

namespace AZCondensed.Provider

variable {d : ℕ}

/-- Companion characterization of `freshTensor`: `T_{Q,g} e = ∇v_{Q,g,e} - e` for every `e`. -/
private theorem freshTensor_mulVec (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d)
    (e : Vec d) : ∀ᵐ y ∂volume.restrict (cube z m),
      matVecMul (freshTensor M z m g ω y) e =
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (freshSolutionZeroTrace M z m g ω e)) y := by
  let F := freshSolutionZeroTrace M z m g ω
  have h0 : F 0 = 0 := by simpa using freshSolutionZeroTrace_smul_add M z m g ω 1 0 0
  let A : Vec d →ₗ[ℝ] VectorL2 (cube z m) :=
    { toFun := fun e ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (F e))
      map_add' := fun a b ↦ by
        have h : F (a + b) = F a + F b := by simpa using freshSolutionZeroTrace_smul_add M z m g ω 1 a b
        simp only [h, map_add]
      map_smul' := fun c a ↦ by
        have h : F (c • a) = c • F a := by simpa [h0, F] using freshSolutionZeroTrace_smul_add M z m g ω c a 0
        simp only [h, map_smul, RingHom.id_apply] }
  have hs : ∀ s : Finset (Fin d), ∀ᵐ y ∂volume.restrict (cube z m),
      (∑ j ∈ s, e j • A (Pi.single j 1) : VectorL2 (cube z m)) y =
        ∑ j ∈ s, e j • A (Pi.single j 1) y := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z m))] with y h
      simpa only [Finset.sum_empty, Pi.zero_apply] using h
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [ih, Lp.coeFn_add (e a • A (Pi.single a 1)) (∑ j ∈ s, e j • A (Pi.single j 1)),
        Lp.coeFn_smul (e a) (A (Pi.single a 1))] with y h1 h2 h3
      rw [h2, Pi.add_apply, h1, h3, Pi.smul_apply]
  have hA : A e = ∑ j, e j • A (Pi.single j 1) := by
    conv_lhs => rw [show e = ∑ j, e j • (Pi.single j 1 : Vec d) by
      funext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  filter_upwards [hs Finset.univ] with y hy
  change _ = A e y
  rw [hA, hy]
  funext i
  rw [Finset.sum_apply]
  change ∑ j, freshTensor M z m g ω y i j * e j = _
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The tensor `T_{Q,g}` is characterized by `T_{Q,g} e = ∇v_{Q,g,e} - e`
for every `e`, almost everywhere in `Q = z + □_m`. -/
theorem ae_eq_freshTensor_iff (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) (S : Vec d → Mat d) :
    S =ᵐ[volume.restrict (cube z m)] freshTensor M z m g ω ↔
      ∀ e : Vec d, ∀ᵐ y ∂volume.restrict (cube z m), matVecMul (S y) e =
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (freshSolutionZeroTrace M z m g ω e)) y :=
  by
    constructor
    · intro h e
      filter_upwards [h, freshTensor_mulVec M z m g ω e] with y h1 h2
      rw [h1, h2]
    · intro h
      filter_upwards [ae_all_iff.2 fun j : Fin d ↦ h (Pi.single j 1)] with y hy
      funext i j
      have h1 := congrFun (hy j) i
      have h2 : matVecMul (S y) (Pi.single j 1) i = S y i j := by
        change Matrix.mulVec (S y) (Pi.single j 1) i = _
        simp
      rw [← h2, h1]; rfl

end AZCondensed.Provider
