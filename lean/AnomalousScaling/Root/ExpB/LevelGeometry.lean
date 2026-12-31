module

public import AnomalousScaling.Root.ExpB.CubeFamilies

/-! # The near and far parts of the test families -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Classical

namespace AnomalousScaling.Root

/-- The near centres of `𝒫_l` in the proof of part (b). -/
@[expose] noncomputable def rootLevelNear {d : ℕ} (V : Window d) (l : ℤ)
    (Q : Finset (Vec d)) : Finset (Vec d) :=
  (rootTestCentres V.scale l Q).filter fun x ↦ V.IsNear (rotCube (V.rot : Mat d) x (rootTestScale V.scale l))

/-- The far centres of `𝒫_l` in the proof of part (b). -/
@[expose] noncomputable def rootLevelFar {d : ℕ} (V : Window d) (l : ℤ)
    (Q : Finset (Vec d)) : Finset (Vec d) :=
  (rootTestCentres V.scale l Q).filter fun x ↦ ¬ V.IsNear (rotCube (V.rot : Mat d) x (rootTestScale V.scale l))

/-- Either maximum at level `l`, by supplying the far or near centres. -/
@[expose] noncomputable def rootLevelMaximum {d : ℕ} [NeZero d] (M : ABKModel d)
    (V : Window d) (l L : ℤ) (S : Finset (Vec d)) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l (rootTestScale V.scale l) L ω

end AnomalousScaling.Root
