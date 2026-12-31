module

public import QuenchedIntermittency.Frozen.Defs.restrictShell
import QuenchedIntermittency.Flat.AN.Gaussian.Scaled
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # The restriction is additive on shells whose values add

If the values of three shells satisfy `t = s + s'`, then `restrictShell t = restrictShell s +
restrictShell s'`: the stored derivatives are derivatives of the values, hence determined by them
(`HasFDerivAt.unique`).  The same holds after the triadic scaling.
Source: *Quenched intermittency*, `sections/01-statements.tex:180` (`𝐣_0 = 𝐠_0 + 𝐫_0`),
`07-flat.tex:98`. -/

public section

open Filter Topology Homogenization Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d : ℕ}

theorem qianG_restrictShell_add (s s' t : ShellField d)
    (h : ∀ x, t.val.1 x = s.val.1 x + s'.val.1 x) :
    restrictShell t = restrictShell s + restrictShell s' := by
  have h1 (x : Vec d) : t.val.2.1 x = s.val.2.1 x + s'.val.2.1 x :=
    (t.property.1 x).unique (((s.property.1 x).add (s'.property.1 x)).congr_of_eventuallyEq
      (Eventually.of_forall h))
  have h2 (x : Vec d) : t.val.2.2 x = s.val.2.2 x + s'.val.2.2 x :=
    (t.property.2.1 x).unique (((s.property.2.1 x).add (s'.property.2.1 x)).congr_of_eventuallyEq
      (Eventually.of_forall h1))
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun x ↦ ?_)
    (Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_)))
  · simp [restrictShell, restrictShellTriple, h]
  · simp [restrictShell, restrictShellTriple, h1]
  · simp [restrictShell, restrictShellTriple, h2]
    rfl

/-- The values of `triadicScale γ k` add when those of the shells do. -/
theorem qianG_restrictShell_triadicScale_add (γ : ℝ) (k : ℤ) (s s' t : ShellField d)
    (h : ∀ x, t.val.1 x = s.val.1 x + s'.val.1 x) :
    restrictShell (ShellField.triadicScale γ k t) =
      restrictShell (ShellField.triadicScale γ k s) + restrictShell (ShellField.triadicScale γ k s') :=
  qianG_restrictShell_add _ _ _ fun x ↦ by simp [ShellField.triadicScale_apply, h, smul_add]

end QuenchedIntermittency
