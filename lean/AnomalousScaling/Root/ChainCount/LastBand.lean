module

public import Homogenization.Geometry.TriadicCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chains of windows and the last band

The chains of AZ §7 (`sections/07-root.tex:139–141`) and Lemma `l.root.count`(d)
(`07-root.tex:162–167`, proof `07-root.tex:465–473`). A window `(R, y_k, l_k)` of a chain is
recorded by its centre `y_k` and scale `l_k`: the rotation `R` is common to the chain and does not
enter. The cube `y + □_l` is `y +ᵥ openCubeSet (originCube d l)`.
-/

public section

open Homogenization
open scoped Pointwise

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- A chain of windows with `b + 1` members, scales `l`, centres `y` and marked scales `T`:
`b ≥ 1`; `T` is a set of marked scales (distinct elements differ by at least `h`); the scales
lie in `T`, drop by at least `h` at each step and span at most `Nstar * h`; and
`y_k ∈ 3^(l_k - 2) ℤ^d`, with `y_k` in `y_{k-1} + □_{l_{k-1} - 2}`. -/
@[expose] def IsWindowChain (h Nstar : ℕ) (T : Finset ℤ) (b : ℕ) (l : Fin (b + 1) → ℤ)
    (y : Fin (b + 1) → Vec d) : Prop :=
  1 ≤ b ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → (h : ℤ) ≤ |s - t|) ∧
    (∀ k, l k ∈ T) ∧
    (∀ k : Fin b, (h : ℤ) ≤ l k.castSucc - l k.succ) ∧
    l 0 - l (Fin.last b) ≤ (Nstar : ℤ) * h ∧
    (∀ k, ∃ z : Fin d → ℤ, y k = (3 : ℝ) ^ (l k - 2) • fun i ↦ (z i : ℝ)) ∧
    ∀ k : Fin b, y k.succ ∈ y k.castSucc +ᵥ openCubeSet (originCube d (l k.castSucc - 2))

end AnomalousScaling.Root
