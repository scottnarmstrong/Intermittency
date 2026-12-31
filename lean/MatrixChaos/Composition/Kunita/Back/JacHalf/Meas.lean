module

public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Jets

/-! # Measurability of the Jacobian correction sum

The sum `∑_k (c_k/2) (D f_k(X_{k+1}) z̄_k - D f_k(X_k) z̄_k + D f_k(X_k) (z_{k+1} - z_k))` of
`IsFlowDriver.exists_lintegral_jac_strat_le`, with `f_k = V_{τ_{k+1}} - V_{τ_k}`, is a random vector
when `X_k` and `z_k` are random vectors (derivatives of a smooth random field at a measurable random
point are measurable).
-/

public section

open MeasureTheory Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Measurability of the Jacobian correction sum.** -/
theorem IsFlowDriver.measurable_jac_sum (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ} {τ : ℕ → ℝ≥0}
    (c : ℕ → ℝ) {X z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k ≤ N, Measurable (X k))
    (hz : ∀ k ≤ N, Measurable (z k)) :
    Measurable fun ω => ∑ k ∈ range N, (c k / 2) • (
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω)) := by
  refine Finset.measurable_sum _ fun k hk => ?_
  have hk' : k + 1 ≤ N := mem_range.1 hk
  have hD : ∀ j ≤ N, Measurable fun ω => fderiv ℝ (fun y => V (τ (k + 1)) ω y -
      V (τ k) ω y) (X j ω) := fun j hj =>
    (measurable_fderiv_comp (fun ω => (h.contDiff_increment (τ k) (τ (k + 1)) ω).of_le (by norm_num))
      (fun y => ((h.measurable _ y).sub (h.measurable _ y)).stronglyMeasurable) (hX j hj)).measurable
  have hA : ∀ {A : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {v : Ω → EuclideanSpace ℝ (Fin d)}, Measurable A → Measurable v → Measurable fun ω => A ω (v ω) :=
    fun hA hv => (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hv)
  have hm : Measurable fun ω => (1 / 2 : ℝ) • (z k ω + z (k + 1) ω) :=
    ((hz k (by omega)).add (hz (k + 1) hk')).const_smul (1 / 2 : ℝ)
  exact ((((hA (hD (k + 1) hk') hm).sub (hA (hD k (by omega)) hm)).add
    (hA (hD k (by omega)) ((hz (k + 1) hk').sub (hz k (by omega))))).const_smul (c k / 2))

end MatrixChaos
