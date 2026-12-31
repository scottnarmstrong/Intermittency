module

public import IntermittentField.Frozen.Defs.signedGradientPairing
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Curl-free columns of `𝟙_D J⁰₀`

`sections/01-statements.tex:186`, `sections/07-inviscid.tex:183`. Unfolding `signedGradientPairing`
at `Φ = single i k (∂_jφ)` gives `−∫ w_{e_k} ∂_i∂_jφ + δ_{ik} ∫_D ∂_jφ`; the second derivatives of
`φ` are symmetric and `∫_D ∂_jφ = ∫_{ℝ^d} ∂_jφ = 0`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

/-- The pairing against a field supported in a single matrix entry `(a, k)`. -/
theorem sgcurl_pairing_single [NeZero d] (ω : ℤ → ShellField d) (a k : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    signedGradientPairing ω (fun x ↦ Matrix.single a k (g x)) =
      -(∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
          vecDot (Pi.single k 1) (WithLp.ofLp x)) * fderiv ℝ g x (EuclideanSpace.single a 1)) +
        if a = k then ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, g x else 0 := by
  have hz : ∀ i k' : Fin d, ¬(i = a ∧ k' = k) →
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Matrix.single a k (g y) i k') = fun _ ↦ 0 :=
    fun i k' h ↦ funext fun y ↦ Matrix.single_apply_of_ne _ _ _ _ _ (fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩)
  unfold signedGradientPairing
  congr 1
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      rw [hz a k' (fun h ↦ hk' h.2)]; simp
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [hz i k' (fun h ↦ hi h.1)]; simp
    · simp
  · by_cases h : a = k
    · subst h
      rw [Finset.sum_eq_single a]
      · simp
      · intro k' _ hk'
        simp [Ne.symm hk']
      · simp
    · rw [ite_eq_right_iff.2 (fun h' ↦ absurd h' h)]
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      have : ¬(a = k' ∧ k = k') := fun h' ↦ h (h'.1.trans h'.2.symm)
      simp [this]
