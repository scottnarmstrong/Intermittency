module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! # Step 4 of Proposition 9.2: the Fredholm alternative and the analytic inverse

Source: `sections/07-flat.tex:69–70` (Step 4) and Step 5. If `T : E →L E` is compact on a Banach space
and `T z = z` forces `z = 0`, then `1 - T` is a unit of `E →L E` (`qiflatB_isUnit_one_sub`, Mathlib's
Fredholm alternative at `μ = 1`). If this holds for every `T h`, `h` in a Banach space `B`, with
`h ↦ 1 - T h` analytic, then `h ↦ (1 - T h)⁻¹ u` is real-analytic on `B`
(`qiflatB_analyticOnNhd_solution`). -/

public section

namespace QuenchedIntermittency.Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fredholm alternative at `1`.** A compact `T` on a normed space with no nonzero fixed point has
`1 - T` a unit of the algebra of continuous endomorphisms. -/
theorem qiflatB_isUnit_one_sub [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    (hz : ∀ z, T z = z → z = 0) : IsUnit (1 - T) := by
  rcases hT.hasEigenvalue_or_mem_resolventSet (μ := 1) one_ne_zero with h | h
  · obtain ⟨z, hz0⟩ := h.exists_hasEigenvector
    have := hz z (by simpa using hz0.apply_eq_smul)
    exact absurd this hz0.2
  · simpa using spectrum.mem_resolventSet_iff.1 h

/-- The inverse `(1 - T)⁻¹` applied to `u`: `Ring.inverse (1 - T) u`. -/
theorem qiflatB_inverse_sub_apply {T : E →L[ℝ] E} (hT : IsUnit (1 - T)) (u : E) :
    (Ring.inverse (1 - T)) u - T (Ring.inverse (1 - T) u) = u := by
  obtain ⟨S, hS⟩ := hT
  rw [← hS, Ring.inverse_unit]
  have := congrArg (fun A : E →L[ℝ] E ↦ A u) S.mul_inv
  simpa [hS] using this

/-- If `F : B → 𝓛(E)` is analytic and every `F h` is a unit, then `h ↦ (F h)⁻¹ u` is analytic on `B`
(inversion is analytic on the units of a Banach algebra, evaluation at `u` is linear). -/
theorem qiflatB_analyticOnNhd_solution [CompleteSpace E] {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (F : B → E →L[ℝ] E) (hF : AnalyticOnNhd ℝ F Set.univ)
    (hu : ∀ h, IsUnit (F h)) (u : E) :
    AnalyticOnNhd ℝ (fun h ↦ Ring.inverse (F h) u) Set.univ := by
  intro h₀ _
  have h2 : AnalyticAt ℝ (fun A : E →L[ℝ] E ↦ Ring.inverse A) (F h₀) :=
    analyticAt_inverse (𝕜 := ℝ) (hu h₀).unit
  have h3 : AnalyticAt ℝ (fun A : E →L[ℝ] E ↦ A u) (Ring.inverse (F h₀)) :=
    (ContinuousLinearMap.apply ℝ E u).analyticAt _
  exact h3.comp_of_eq (h2.comp_of_eq (hF h₀ (Set.mem_univ _)) rfl) rfl

end QuenchedIntermittency.Flat
