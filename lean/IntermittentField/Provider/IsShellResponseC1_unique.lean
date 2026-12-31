module

public import IntermittentField.Frozen.Defs.IsShellResponseC1

/-! Proof of the theorem `IntermittentField.IsShellResponseC1.unique` (`sections/01-statements.tex:412-414,
sections/10-second.tex:59-72, sections/10-second.tex:88-89`). -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem IsShellResponseC1.unique [NeZero d] {F : Vec d → Vec d} {g g' : Vec d → ℝ}
    (h : IsShellResponseC1 F g) (h' : IsShellResponseC1 F g') : g = g' := by
  funext x
  by_cases hx : x ∈ closure (cube (0 : Vec d) 0)
  · have hD : EqOn g g' (cube (0 : Vec d) 0) :=
      Measure.eqOn_open_of_ae_eq (h.2.1.trans h'.2.1.symm) (cube_isDomain 0 0).1
        (h.1.continuousOn.mono subset_closure) (h'.1.continuousOn.mono subset_closure)
    exact hD.of_subset_closure h.1.continuousOn h'.1.continuousOn subset_closure subset_rfl hx
  · rw [h.2.2 x hx, h'.2.2 x hx]

end IntermittentField.Provider
