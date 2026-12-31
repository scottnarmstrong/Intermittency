module

public import QuenchedIntermittency.Flat.Analytic.Main.Cutoff
public import QuenchedIntermittency.Flat.Analytic.Step1.Data
import AnomalousScaling.Weighted.Base.Locality

/-! # Identification of coefficients on a top-shell fibre -/

public section

open Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- On the closed unit cube, replacing shells in `(-L, 0]` changes the inviscid
coefficient by the difference of the two top-shell sums. -/
theorem qinoflat_coeffField_sub_of_prefix (L : ℕ) {ω ω' : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (hω' : Cutoff.LowerTailGood ω')
    (h : ∀ k ≤ -(L : ℤ), ω' k = ω k) (x : qiholder_Dbar d) :
    (topShellSum L ω' - topShellSum L ω).1.1 x =
      (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d) := by
  classical
  have he : coeffField 0 (-(L : ℤ)) ω' x = coeffField 0 (-(L : ℤ)) ω x := by
    rw [coeffField, dite_eq_left hω', coeffField, dite_eq_left hω,
      Cutoff.coefficientCutoff_apply, Cutoff.coefficientCutoff_apply,
      Weighted.base_cutoff_eq_of_prefix (η := ⟨ω, hω⟩) (ξ := ⟨ω', hω'⟩) le_rfl h]
  have h' := (qiflatC_coeffField_sub_topShellSum 0 L hω' x).trans
    (he.trans (qiflatC_coeffField_sub_topShellSum 0 L hω x).symm)
  change ((topShellSum L ω').1.1 x - (topShellSum L ω).1.1 x : Mat d) = _
  ext i j
  have hij := congrArg (fun A : Mat d ↦ A i j) h'
  change coeffField 0 0 ω' x i j - (topShellSum L ω').1.1 x i j =
    coeffField 0 0 ω x i j - (topShellSum L ω).1.1 x i j at hij
  change (topShellSum L ω').1.1 x i j - (topShellSum L ω).1.1 x i j =
    coeffField 0 0 ω' x i j - coeffField 0 0 ω x i j
  linarith only [hij]

end QuenchedIntermittency.Flat
