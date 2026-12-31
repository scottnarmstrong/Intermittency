module

public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
import SpontaneousStochasticity.DomainTheorem.LocalSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A cutoff times an affine function is in `H^s(ℝ^d)`

`sections/07-inviscid.tex:181-182`: `u⁰_0[ξ] = ℓ_ξ + w_ξ`, and `ℓ_ξ` is replaced on a bounded set `Q` by a
function of `H^s(ℝ^d)` (a smooth compactly supported cutoff times `ℓ_ξ`).
-/

public section

open TopologicalSpace Homogenization
open scoped Distributions

namespace IntermittentField

variable {d : ℕ}

/-- On a bounded set `Q`, the affine function `x ↦ ξ·x` agrees with a function of `H^s(ℝ^d)`
(SS's Bessel carrier `HasSobolevNormLE`), for every order `s`. -/
theorem ivreg_hasSobolevNormLE_affine (ξ : Vec d) (s : ℝ) {Q : Set (Vec d)}
    (hQ : Bornology.IsBounded Q) :
    ∃ (g : Vec d → ℝ) (C : ℝ), SpontaneousStochasticity.HasSobolevNormLE s g C ∧
      ∀ x ∈ Q, g x = vecDot ξ x := by
  obtain ⟨R, hR⟩ := hQ.subset_closedBall (0 : Vec d)
  let b : ContDiffBump (0 : Vec d) := ⟨|R| + 1, |R| + 2, by positivity, by linarith [abs_nonneg R]⟩
  let ζ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x : Vec d ↦ vecDot ξ x := by
    unfold vecDot
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℝ ℝ i)
  obtain ⟨C, hC⟩ := SpontaneousStochasticity.DomainTheorem.domain_memLocalSobolev_of_smooth
    (U := ⊤) (u := fun x : Vec d ↦ vecDot ξ x) s hsm.contDiffOn
    (Filter.EventuallyEq.refl _ _) ζ
  refine ⟨_, C, hC, fun x hx ↦ ?_⟩
  have : ζ x = 1 := b.one_of_mem_closedBall (by
    have := hR hx
    rw [Metric.mem_closedBall] at this ⊢
    linarith [le_abs_self R])
  simp [this]

end IntermittentField
