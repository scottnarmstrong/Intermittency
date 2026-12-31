module

public import IntermittentField.Frozen.Defs.shellResponseC1
import IntermittentField.Frozen.shellResponseC1_eq

/-! Proof of the theorem `IntermittentField.isShellResponseC1_shellResponseC1` (`sections/01-statements.tex:412-414,
sections/10-second.tex:59-72, sections/10-second.tex:88-89`). -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem isShellResponseC1_shellResponseC1 [NeZero d] {F : Vec d → Vec d}
    (h : ∃ g, IsShellResponseC1 F g) : IsShellResponseC1 F (shellResponseC1 F) := by
  obtain ⟨g, hg⟩ := h
  rw [shellResponseC1_eq hg]
  exact hg

end IntermittentField.Provider
