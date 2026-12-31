module

public import IntermittentField.Exponents.Joining.Copy.Shell
public import AnomalousScaling.Frozen.Defs.coeffField
import AnomalousScaling.Exports.CutoffP3

/-!
# Joining, Step 1: the two fields agree off `Q_*` (08:200)

Almost surely for the conditional copy `(ω, ω')` of the shells given `𝒢`, both shell sequences are lower-tail good and
the shells of `ω'` of scale `> l` are those of `ω`, the others agree off `Q`; so the coefficient fields
agree on `Qᶜ` for every cutoff.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exjwin_coeff_eq_of_cutoff {ν : ℝ} {ω ω' : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω)
    (h' : Cutoff.LowerTailGood ω') (m : ℤ) (x : Vec d) (hx : ∀ k ≤ m, ω k x = ω' k x) :
    coeffField ν m ω x = coeffField ν m ω' x := by
  simp only [coeffField, h, h', ↓reduceDIte, Cutoff.coefficientCutoff_apply]
  congr 1
  ext i j
  rw [Cutoff.cutoff_apply_entry, Cutoff.cutoff_apply_entry]
  exact tsum_congr fun r ↦ by rw [hx (m - r) (by omega)]


/-- Almost surely, the conditional copy agrees with the original field off `Q` at every cutoff. -/
theorem exjwin_coeff_agree_of_cutoff (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) :
    ∀ᵐ q ∂exjLaw M l Q, ∀ (m : ℤ), ∀ x ∈ Qᶜ,
      coeffField M.nu m q.1 x = coeffField M.nu m q.2 x := by
  have hg : ∀ᵐ ω ∂M.P.toMeasure, Cutoff.LowerTailGood ω := Cutoff.ae_lowerTailGood M
  have h1 : ∀ᵐ q ∂exjLaw M l Q, Cutoff.LowerTailGood q.1 := by
    have := (measurable_fst (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
      (exjLaw M l Q)
    rw [exjLaw_map_fst] at this
    exact this.ae hg
  have h2 : ∀ᵐ q ∂exjLaw M l Q, Cutoff.LowerTailGood q.2 := by
    have := (measurable_snd (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
      (exjLaw M l Q)
    rw [exjLaw_map_snd] at this
    exact this.ae hg
  filter_upwards [h1, h2, exjLaw_ae_gt M l Q, exjLaw_ae_le M l Q] with q g1 g2 hgt hle m x hx
  refine exjwin_coeff_eq_of_cutoff g1 g2 m x fun k _ ↦ ?_
  by_cases hkl : k ≤ l
  · exact hle k hkl x hx
  · rw [hgt k (not_le.1 hkl)]

theorem exjwin_coeff_agree (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) :
    ∀ᵐ q ∂exjLaw M l Q, ∀ x ∈ Qᶜ, coeffField M.nu 0 q.1 x = coeffField M.nu 0 q.2 x :=
  (exjwin_coeff_agree_of_cutoff M l Q).mono fun _ h ↦ h 0

end IntermittentField
