module

public import IntermittentField.Second.Pathwise.Equation
import IntermittentField.Second.Dirichlet.Skew

/-!
# Smooth compactly supported skew fields and their divergences
-/

public section

open Homogenization IntermittentField Set
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ} {h : Vec d → Mat d}

/-- Taking the column divergence preserves smoothness and compact support. -/
theorem sopathDiv_smooth_compact (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) :
    ContDiff ℝ (⊤ : ℕ∞) (sopathDiv h) ∧ HasCompactSupport (sopathDiv h) := by
  constructor
  · apply contDiff_pi.2
    intro j
    refine ContDiff.sum fun i _ ↦ ?_
    have he := sodir_entry_contDiff hh i j
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun y ↦ h y i j)) := he.fderiv_right (by simp)
    exact hd.clm_apply contDiff_const
  · refine hhc.mono' ?_
    intro x hx
    by_contra hn
    have hz (i j : Fin d) : fderiv ℝ (fun y ↦ h y i j) x = 0 := by
      apply fderiv_of_notMem_tsupport ℝ
      exact fun he ↦ hn (tsupport_comp_subset (g := fun M : Mat d ↦ M i j) rfl h he)
    exact hx (funext fun j ↦ by simp [sopathDiv, hz])

end QuenchedIntermittency.Gaussian

end
