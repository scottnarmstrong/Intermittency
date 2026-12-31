module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.funPairing
public import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.Var.Pairing
import MatrixChaos.Separable.Mart.Moments

/-! # The pairing `⟨Φ, E_t⟩` as a random variable

For `Φ ∈ L²` with bounded support, `⟨Φ, E_t⟩` is square integrable and equals
`∫ Φ : (E_t - Id) dx + ∫ Φ : Id dx`.

Source: *Matrix multiplicative chaos*, `sections/10-pf-noise.tex:31`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {hX : IsSepNoise P X (1 / 2) (1 / 2) k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- For a.e. `ω` the integrand of `⟨Φ, E_t⟩` is integrable, and `⟨Φ, E_t⟩` is in `L²(P)`, with
`E⟨Φ, E_t⟩² ≤ 2 E⟨Φ, E_t - Id⟩² + 2 ⟨Φ, Id⟩²`. -/
theorem noiseVar_funPairing (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsJointVersion hX β E')
    (t : ℝ≥0) (hΦm : ∀ i j, Measurable fun x => Φ x i j)
    (hΦ2 : ∀ i j, MemLp (fun x => Φ x i j) 2) {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hΦs : ∀ x, x ∉ Metric.ball c r → Φ x = 0) :
    (∀ᵐ ω ∂P, Integrable fun x => frob (Φ x) (E' t ω x)) ∧
      MemLp (fun ω => funPairing Φ (E' t ω)) 2 P ∧
      ∫ ω, funPairing Φ (E' t ω) ^ 2 ∂P ≤
        2 * ∫ ω, (∫ x, frob (Φ x) (E' t ω x - 1)) ^ 2 ∂P + 2 * (∫ x, frob (Φ x) 1) ^ 2 := by
  have hΦ := integrable_entry_of_memLp_ball hΦ2 hΦs
  have h1 : Integrable fun x => frob (Φ x) 1 := by
    simp only [frob_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hΦ i j).mul_const _
  obtain ⟨hae, hsq, -⟩ := noiseVar_pairing hd hk hE' t one_pos hΦm hΦ2 hΦs
  simp only [one_smul] at hae hsq
  have hsplit : ∀ x ω, frob (Φ x) (E' t ω x) = frob (Φ x) (E' t ω x - 1) + frob (Φ x) 1 := by
    intro x ω
    simp only [frob_eq_sum_entries, ← Finset.sum_add_distrib, ← mul_add, Matrix.sub_apply,
      sub_add_cancel]
  have hint : ∀ᵐ ω ∂P, Integrable fun x => frob (Φ x) (E' t ω x) := by
    filter_upwards [hae] with ω hω
    simp only [hsplit _ ω]
    exact hω.add h1
  have heq : (fun ω => funPairing Φ (E' t ω)) =ᵐ[P]
      fun ω => (∫ x, frob (Φ x) (E' t ω x - 1)) + ∫ x, frob (Φ x) 1 := by
    filter_upwards [hae] with ω hω
    rw [funPairing, ← integral_add hω h1]
    simp only [hsplit _ ω]
  have hm : StronglyMeasurable fun ω => funPairing Φ (E' t ω) := by
    have h : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        frob (Φ p.2) (E' t p.1 p.2) := by
      simp only [frob_eq_sum_entries]
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((hΦm i j).comp measurable_snd).mul
          ((Separable.sepMart_measurable_entry hE' t i j).comp measurable_swap)
    exact h.stronglyMeasurable.integral_prod_right'
  have hbd : ∀ᵐ ω ∂P, funPairing Φ (E' t ω) ^ 2 ≤
      2 * (∫ x, frob (Φ x) (E' t ω x - 1)) ^ 2 + 2 * (∫ x, frob (Φ x) 1) ^ 2 := by
    filter_upwards [heq] with ω hω
    rw [hω, ← mul_add]
    exact add_sq_le
  have hdom : Integrable (fun ω =>
      2 * (∫ x, frob (Φ x) (E' t ω x - 1)) ^ 2 + 2 * (∫ x, frob (Φ x) 1) ^ 2) P :=
    (hsq.const_mul 2).add (integrable_const _)
  have hi : Integrable (fun ω => funPairing Φ (E' t ω) ^ 2) P := by
    refine hdom.mono' (hm.measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hbd] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hint, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi,
    (integral_mono_ae hi hdom hbd).trans_eq ?_⟩
  rw [integral_add (hsq.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

end MatrixChaos.Noise
