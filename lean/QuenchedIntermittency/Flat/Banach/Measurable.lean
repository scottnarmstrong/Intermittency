module

public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import AnomalousScaling.Exports.ShellPolish
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Borel measurability of `restrictShell` and `topShellSum`

`SkewC2 d` carries the σ-algebra it inherits as a subtype of `C2Triple d` (a product of the Borel
σ-algebras of the sup-normed spaces of continuous maps); it is the Borel σ-algebra of its norm topology.
The restriction `restrictShell : ShellField d → SkewC2 d` is continuous for the compact-open topology
of the Polish shell space (`AnomalousScaling.Exports.ShellPolish`), hence Borel measurable, and so is
`topShellSum L` on `ℤ → ShellField d` with the product σ-algebra.
Source: `sections/01-statements.tex:169-174` (e.AN). -/

public section

open MeasureTheory Topology Homogenization Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The Borel σ-algebra of the sup-normed triples. -/
instance : BorelSpace (C2Triple d) := Prod.borelSpace

/-- The inherited σ-algebra of `SkewC2 d` is its Borel σ-algebra. -/
instance : BorelSpace (SkewC2 d) := Subtype.borelSpace _

/-- The triple `(j, ∂j, ∂²j)` of a shell depends continuously on `j` (compact-open topology). -/
theorem qibanach_continuous_restrictShellTriple :
    Continuous (restrictShellTriple : ShellField d → C2Triple d) := by
  have hK : Continuous fun (j : ShellField d) ↦ j.val.1 :=
    continuous_fst.comp continuous_subtype_val
  have hK1 : Continuous fun (j : ShellField d) ↦ j.val.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hK2 : Continuous fun (j : ShellField d) ↦ j.val.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  let p : C(Metric.closedBall (0 : Vec d) (1 / 2), Vec d) := ⟨_, continuous_subtype_val⟩
  let Φ : C(Vec d →L[ℝ] (Vec d →L[ℝ] Mat d), Fin d → Fin d → Fin d → Fin d → ℝ) :=
    ⟨fun L l m ↦ derivEntries d (L (Pi.single m 1)) l,
      continuous_pi fun l ↦ continuous_pi fun m ↦ (continuous_apply l).comp
        ((derivEntries d).continuous.comp (continuous_eval_const (Pi.single m 1)))⟩
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact ((ContinuousMap.continuous_postcomp ⟨matEntries d, (matEntries d).continuous⟩).comp
      (ContinuousMap.continuous_precomp p)).comp hK
  · exact ((ContinuousMap.continuous_postcomp ⟨derivEntries d, (derivEntries d).continuous⟩).comp
      (ContinuousMap.continuous_precomp p)).comp hK1
  · exact ((ContinuousMap.continuous_postcomp Φ).comp (ContinuousMap.continuous_precomp p)).comp hK2

/-- `restrictShell : ShellField d → SkewC2 d` is continuous. -/
theorem qibanach_continuous_restrictShell :
    Continuous (restrictShell : ShellField d → SkewC2 d) :=
  (qibanach_continuous_restrictShellTriple).subtype_mk _

/-- `restrictShell` is Borel measurable on the Polish shell space. -/
theorem qibanach_measurable_restrictShell : Measurable (restrictShell : ShellField d → SkewC2 d) :=
  qibanach_continuous_restrictShell.measurable

/-- `topShellSum L` is Borel measurable on the realizations `ℤ → ShellField d` (product σ-algebra). -/
theorem qibanach_measurable_topShellSum (L : ℕ) :
    Measurable (topShellSum L : (ℤ → ShellField d) → SkewC2 d) := by
  unfold topShellSum
  exact Finset.measurable_sum _ fun n _ ↦
    qibanach_measurable_restrictShell.comp (measurable_pi_apply (-(n : ℤ)))

end QuenchedIntermittency
