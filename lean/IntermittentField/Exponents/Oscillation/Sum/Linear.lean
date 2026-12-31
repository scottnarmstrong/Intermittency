module

public import IntermittentField.Exponents.Projections.Face

/-!
# The face gradient of `u⁰_0[ξ]` is `𝔹_R ξ` (08:7, 08:191)

If `u⁰_0[ξ] = ∑_k ξ_k u⁰_0[e_k]` (which holds almost surely), the face gradient of `u⁰_0[ξ]` on any cube is the
cell matrix applied to `ξ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem exosc_faceGrad_inviscid (ξ : Vec d) {ω : ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x)
    (c : Vec d) (n : ℤ) :
    cubeFaceGrad c n (inviscidSolution 0 ξ ω) = matVecMul (inviscidCellMatrix 0 c n ω) ξ := by
  funext a
  have hint : ∀ (k : Fin d) (s : ℝ), Integrable (fun x ↦ ξ k * inviscidSolution 0 (Pi.single k 1) ω
      (Function.update x a s)) (volume.restrict (cube c n)) := fun k s ↦
    (integrableOn_cube ((continuous_inviscidSolution 0 _ ω).comp (by fun_prop))).const_mul _
  have hk : ∀ s, cubeFaceAvg c n a s (inviscidSolution 0 ξ ω) =
      ∑ k, ξ k * cubeFaceAvg c n a s (inviscidSolution 0 (Pi.single k 1) ω) := fun s ↦ by
    simp only [cubeFaceAvg, volumeAverage, hlin]
    rw [integral_finsetSum _ fun k _ ↦ hint k s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]; ring
  simp only [cubeFaceGrad, hk, matVecMul, inviscidCellMatrix_apply, cubeFaceGrad, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring


omit [NeZero d] in
/-- A map `U` from `Vec d` to functions which is linear (`U (aξ + bη) = a U ξ + b U η`) is determined by its values
on the coordinate vectors. -/
theorem exosc_linear_sum {U : Vec d → Vec d → ℝ}
    (hU : ∀ (a b : ℝ) (ξ η : Vec d), U (a • ξ + b • η) = a • U ξ + b • U η) (ξ : Vec d) :
    U ξ = fun x ↦ ∑ k, ξ k * U (Pi.single k 1) x := by
  classical
  have h0 : U 0 = 0 := by
    have := hU 0 0 0 0
    simpa using this
  have key : ∀ s : Finset (Fin d), U (∑ k ∈ s, ξ k • (Pi.single k 1 : Vec d)) =
      fun x ↦ ∑ k ∈ s, ξ k * U (Pi.single k 1) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rw [h0]; rfl
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      have := hU 1 1 (ξ k • (Pi.single k 1 : Vec d)) (∑ j ∈ s, ξ j • (Pi.single j 1 : Vec d))
      simp only [one_smul] at this
      rw [this, ih]
      have h1 := hU (ξ k) 0 (Pi.single k 1) 0
      simp only [add_zero, zero_smul, h0] at h1
      rw [h1]
      funext x
      simp [Finset.sum_insert hk]
  have hξ : ξ = ∑ k, ξ k • (Pi.single k 1 : Vec d) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hξ]
  exact key Finset.univ

end IntermittentField
