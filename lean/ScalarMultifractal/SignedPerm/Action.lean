module

public import IntermittentField.Crossover.Columns.Moments

/-! # The signed permutations acting on vectors (Lemma 6.4(b))

Source: `sections/06-pressure.tex:82,90`. The `2^d d!` signed permutations are indexed by
`Equiv.Perm (Fin d) × (Fin d → Bool)`, the pair `(π, ε)` sending `v` to `i ↦ ±v_{π i}`. The index
set is in bijection with the signed permutation matrices of *The intermittent field*, so its orbit
sums are the sums over the matrices, and they are invariant under the action. -/

public section

open Homogenization Homogenization.Book.Ch02
open IntermittentField AnomalousScaling

namespace ScalarMultifractal.SignedPerm

variable {d : ℕ}

/-- The signed permutation `(π, ε)` applied to `v`: the vector `i ↦ ±v_{π i}`, with the sign `-`
where `ε i` is true. -/
abbrev signedPermVec (πε : Equiv.Perm (Fin d) × (Fin d → Bool)) (v : Vec d) : Vec d :=
  fun i ↦ (if πε.2 i then -1 else 1) * v (πε.1 i)

/-- The matrix of `signedPermVec πε`. -/
private def toMat (πε : Equiv.Perm (Fin d) × (Fin d → Bool)) : Mat d :=
  Matrix.of fun i j ↦ if j = πε.1 i then (if πε.2 i then -1 else 1) else 0

private theorem isSignedPermutationMatrix_toMat (πε : Equiv.Perm (Fin d) × (Fin d → Bool)) :
    IsSignedPermutationMatrix (toMat πε) := by
  refine ⟨πε.1.symm, fun j ↦ if πε.2 (πε.1.symm j) then -1 else 1, fun j ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only
    split <;> simp
  · by_cases h : j = πε.1 i
    · subst h
      simp [toMat]
    · have h' : i ≠ πε.1.symm j := fun h' ↦ h (by rw [h', Equiv.apply_symm_apply])
      simp [toMat, h, h']

private theorem toMat_bijective : Function.Bijective
    fun πε : Equiv.Perm (Fin d) × (Fin d → Bool) ↦
      (⟨toMat πε, isSignedPermutationMatrix_toMat πε⟩ : Signed d) := by
  constructor
  · rintro ⟨π, ε⟩ ⟨π', ε'⟩ h
    have hM (i j : Fin d) : toMat (π, ε) i j = toMat (π', ε') i j :=
      congrFun (congrFun (congrArg Subtype.val h) i) j
    have hπ : π = π' := Equiv.ext fun i ↦ by
      by_contra hne
      have := hM i (π i)
      simp only [toMat, Matrix.of_apply, ite_true, ite_eq_right hne] at this
      split at this <;> norm_num at this
    subst hπ
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have := hM i (π i)
    simp only [toMat, Matrix.of_apply, ite_true] at this
    cases h1 : ε i <;> cases h2 : ε' i <;> simp_all <;> norm_num at this
  · rintro ⟨R, σ, s, hs, hR⟩
    refine ⟨(σ.symm, fun i ↦ decide (s (σ.symm i) = -1)), Subtype.ext ?_⟩
    ext i j
    by_cases h : j = σ.symm i
    · subst h
      rcases hs (σ.symm i) with h1 | h1 <;> norm_num [toMat, hR, h1]
    · have h' : i ≠ σ j := fun h' ↦ h (by rw [h', Equiv.symm_apply_apply])
      simp [toMat, hR, h, h']

/-- The pairs `(π, ε)` are in bijection with the signed permutation matrices. -/
noncomputable def signedPermEquiv (d : ℕ) :
    Equiv.Perm (Fin d) × (Fin d → Bool) ≃ Signed d :=
  Equiv.ofBijective _ toMat_bijective

/-- The matrix of `(π, ε)` acts on vectors as `signedPermVec`. -/
theorem signedPermEquiv_mulVec (πε : Equiv.Perm (Fin d) × (Fin d → Bool)) (v : Vec d) :
    matVecMul (signedPermEquiv d πε).1 v = signedPermVec πε v := by
  funext i
  change ∑ j, toMat πε i j * v j = _
  simp [toMat]

/-- A signed permutation preserves the Euclidean norm. -/
theorem vecNorm_signedPermVec (πε : Equiv.Perm (Fin d) × (Fin d → Bool)) (v : Vec d) :
    vecNorm (signedPermVec πε v) = vecNorm v := by
  rw [← signedPermEquiv_mulVec]
  exact vecNorm_matVecMul_orthogonal ((Matrix.mem_orthogonalGroup_iff _ _).2
    (signedPermEquiv d πε).2.mul_transpose_self) v

/-- Orbit sums are invariant under the action of a signed permutation matrix. -/
theorem sum_signedPermVec_matVecMul {R : Mat d} (hR : IsSignedPermutationMatrix R)
    (F : Vec d → ℝ) (v : Vec d) :
    ∑ πε, F (matVecMul R (signedPermVec πε v)) = ∑ πε, F (signedPermVec πε v) := by
  obtain ⟨ρ, hρ⟩ := (signedPermEquiv d).surjective ⟨R, hR⟩
  have hinj : Function.Injective fun πε : Equiv.Perm (Fin d) × (Fin d → Bool) ↦
      ((ρ.1.trans πε.1, fun i ↦ xor (ρ.2 i) (πε.2 (ρ.1 i))) :
        Equiv.Perm (Fin d) × (Fin d → Bool)) := by
    rintro ⟨π, ε⟩ ⟨π', ε'⟩ h
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simpa using congrArg (fun z ↦ z.1 (ρ.1.symm i)) h
    · simpa using congrArg (fun z ↦ z.2 (ρ.1.symm i)) h
  conv_rhs => rw [← (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)).sum_comp]
  refine Finset.sum_congr rfl fun πε _ ↦ congrArg F ?_
  rw [show R = (signedPermEquiv d ρ).1 by rw [hρ], signedPermEquiv_mulVec]
  funext i
  simp only [signedPermVec, Equiv.ofBijective_apply, Equiv.trans_apply]
  cases ρ.2 i <;> cases πε.2 (ρ.1 i) <;> simp

end ScalarMultifractal.SignedPerm
