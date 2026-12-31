module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Ext.Scale.FaceGe

/-!
# (e.ex.face), the lower bounds (08:25-29)

`𝒮^ν_p(m; n) ≥ (3/4)^p` for `ν > 0` and `𝒮⁰_p(N) ≥ (3/4)^p`: the case `p ≥ 2` of `scale_face`, which holds for every
`p ≥ 1` (Jensen's inequality for the mean matrix, `Ext/Scale/FaceGe.lean`).
-/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- (e.ex.face), lower bounds: `𝒮^ν_p(m; n) ≥ (3/4)^p` for every `ν > 0` (every model), and
`𝒮⁰_p(N) ≥ (3/4)^p`. -/
theorem exconv_face (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
        (∀ (m n : ℤ) (hl : n + 2 ≤ m), ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ structureFn M e' p m n hl) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N), ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ inviscidStructureFn M e' p N hN := by
  obtain ⟨γA, hγA, H⟩ := scale_face d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp ↦ H γ hγ hle M hM hrot e' he p (by linarith)⟩

end IntermittentField
