module

public import SpontaneousStochasticity.Twoform.ComplexRoot

/-! # Positive square roots on real Hilbert spaces -/

public section

namespace SpontaneousStochasticity.Twoform

open Interfaces.Twoform

private theorem twoform_isPositive_conj
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℝ] K) (B : H →L[ℝ] H) :
    (e.conjStarAlgEquiv B).IsPositive ↔ B.IsPositive :=
  LinearMap.isPositive_linearIsometryEquiv_conj_iff e

/-- Existence and uniqueness of the positive square root for a bounded
operator on a real Hilbert space. -/
theorem positiveSquareRootExistsUniqueStmt_cond : positiveSquareRootExistsUniqueStmt := by
  intro H _ _ _ B hB
  obtain ⟨indices, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  let e := b.repr
  let C := e.conjStarAlgEquiv
  have hc : (C B).IsPositive := (twoform_isPositive_conj e B).2 hB
  obtain ⟨W, hW, hu⟩ := twoform_positiveSquareRoot_lp (C B) hc
  refine ⟨C.symm W, ⟨?_, ?_⟩, ?_⟩
  · apply (twoform_isPositive_conj e _).1
    change (C (C.symm W)).IsPositive
    rw [C.apply_symm_apply]
    exact hW.1
  · have hs : W * W = C B := hW.2
    change C.symm W * C.symm W = B
    rw [← map_mul, hs, C.symm_apply_apply]
  · intro S hS
    apply C.injective
    change C S = C (C.symm W)
    rw [C.apply_symm_apply]
    apply hu
    refine ⟨(twoform_isPositive_conj e _).2 hS.1, ?_⟩
    change C S * C S = C B
    have hs : S * S = B := hS.2
    rw [← map_mul, hs]

end SpontaneousStochasticity.Twoform
