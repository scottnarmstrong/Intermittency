module

public import MatrixChaos.Composition.Smooth.Moments.Faa
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Measurability of the operator norm of a random multilinear map

A multilinear map on `ℝ^d` is the sum over the standard basis tuples (`flowJet_expand`), so it is a
continuous linear function of its array of values on basis tuples; the operator norm of a random
multilinear map is therefore measurable as soon as its array of values is.
-/

public section

open Finset MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- The continuous linear map from arrays of vectors to the multilinear maps with these values on
the standard basis tuples. -/
private noncomputable def jetOfArr (n : ℕ) :
    ((Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) :=
  ∑ a : Fin n → Fin d, (ContinuousMultilinearMap.smulRightL ℝ
    (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
      (fun l => EuclideanSpace.proj (a l)))).comp (ContinuousLinearMap.proj a)

private theorem jetOfArr_basisTuple {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) :
    jetOfArr n (fun a => L (basisTuple a)) = L := by
  ext w
  rw [flowJet_expand L w]
  simp [jetOfArr]

/-- The operator norm of a random multilinear map is measurable when its array of values on the
standard basis tuples is. -/
theorem measurable_norm_of_basisTuple {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {L : Ω → ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))}
    (h : Measurable fun ω a => L ω (basisTuple a)) : Measurable fun ω => ‖L ω‖ := by
  have e : (fun ω => ‖L ω‖) = (fun z => ‖jetOfArr n z‖) ∘ fun ω a => L ω (basisTuple a) := by
    funext ω
    simp [jetOfArr_basisTuple]
  rw [e]
  exact (continuous_norm.comp (jetOfArr n).continuous).measurable.comp h

end MatrixChaos
