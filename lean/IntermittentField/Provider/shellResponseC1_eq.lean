module

public import IntermittentField.Frozen.Defs.shellResponseC1
import IntermittentField.Frozen.IsShellResponseC1_unique

/-! Proof of the theorem `IntermittentField.shellResponseC1_eq` (`sections/01-statements.tex:412-414,
sections/10-second.tex:59-72, sections/10-second.tex:88-89`). -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem shellResponseC1_eq [NeZero d] {F : Vec d → Vec d} {g : Vec d → ℝ}
    (h : IsShellResponseC1 F g) : shellResponseC1 F = g := by
  have hex : ∃ g, IsShellResponseC1 F g := ⟨g, h⟩
  simp only [shellResponseC1, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique h

end IntermittentField.Provider
