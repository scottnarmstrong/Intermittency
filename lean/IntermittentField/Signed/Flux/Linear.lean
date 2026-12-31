module

public import IntermittentField.Signed.Flux.IsPairing
import IntermittentField.Inviscid.Balance.Flux.Path
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# Bilinearity of the flux `j_ξ(ψ)`

`sections/07-inviscid.tex:196-198, 274-275`. On `Ω₂`, `ξ ↦ j_ξ(ψ)` is linear (`sgflux_comb_slope`; from `ivbalF_comb`,
the `L²` bounds `ivbal_G_bound` and uniqueness of limits) and `ψ ↦ j_ξ(ψ)` is linear on admissible fields
(`sgflux_comb_field`); `sgflux_bilinear` is the expansion used in the polarization.
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- `𝟙_D ∂_i u^{ν_n}[ξ]` is a.e. linear in `ξ`. -/
theorem sgflux_G_comb (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (c c' : ℝ) (ξ η : Vec d) (n : ℕ)
    (i : Fin d) : ivbalG σ₀ ω (c • ξ + c' • η) n i =ᵐ[volume]
      fun x ↦ c * ivbalG σ₀ ω ξ n i x + c' * ivbalG σ₀ ω η n i x := by
  filter_upwards [ivbalF_comb σ₀ ω c c' ξ η n i] with x hx
  rw [ivbalG_eq, ivbalG_eq, ivbalG_eq, hx]
  by_cases h : x ∈ D
  · simp [h]; ring
  · simp [h]

omit [NeZero d] in
/-- Admissible fields are closed under sums. -/
theorem sgflux_admissible_add {γ : ℝ} {ψ ψ' : Vec d → Vec d} (h : ivbalAdmissible γ ψ) (h' : ivbalAdmissible γ ψ') :
    ivbalAdmissible γ (fun x ↦ ψ x + ψ' x) := by
  refine ⟨fun i ↦ ?_, h.2.1.add h'.2.1, ?_⟩
  · obtain ⟨C, hC⟩ := h.1 i
    obtain ⟨C', hC'⟩ := h'.1 i
    exact ⟨_, by simpa using ivreg_hasSobolevNormLE_lin 1 1 hC hC'⟩
  · exact (tsupport_add ψ ψ').trans (Set.union_subset h.2.2 h'.2.2)

/-- The pairing `ivbalPair` is linear in the slope, for an admissible field. -/
theorem sgflux_pair_comb_slope (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (c c' : ℝ) (ξ η : Vec d) (n : ℕ) {ψ : Vec d → Vec d}
    (hψ : ivbalAdmissible M.gamma ψ) :
    ivbalPair σ₀ ω (c • ξ + c' • η) n ψ = c * ivbalPair σ₀ ω ξ n ψ + c' * ivbalPair σ₀ ω η n ψ := by
  have hdual i : MemLp (ivbalDual ω ψ i) 2 volume :=
    ivflux_memLp (ivbal_dual_admissible M hγ hω.1 hψ i).choose_spec
  have hG (ζ : Vec d) i : MemLp (ivbalG σ₀ ω ζ n i) 2 volume := by
    obtain ⟨A, t, -, hb⟩ := ivbal_G_bound M hγ σ₀ hω ζ
    exact ivflux_memLp (hb n i).1
  rw [ivbal_pair_eq σ₀ ω _ n ψ (hG _) hdual, ivbal_pair_eq σ₀ ω ξ n ψ (hG _) hdual,
    ivbal_pair_eq σ₀ ω η n ψ (hG _) hdual, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Integrable (fun x ↦ ivbalG σ₀ ω ξ n i x * ivbalDual ω ψ i x) := (hG ξ i).integrable_mul (hdual i)
  have h2 : Integrable (fun x ↦ ivbalG σ₀ ω η n i x * ivbalDual ω ψ i x) := (hG η i).integrable_mul (hdual i)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul c) (h2.const_mul c')]
  refine integral_congr_ae ?_
  filter_upwards [sgflux_G_comb σ₀ ω c c' ξ η n i] with x hx
  rw [hx]; ring

/-- **The flux is linear in the slope** (07:196, "by linearity in `ξ`"): on `Ω₂`, for every field `ψ`. -/
theorem sgflux_comb_slope (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (c c' : ℝ) (ξ η : Vec d) (ψ : Vec d → Vec d) :
    ivbalFlux M.gamma σ₀ ω (c • ξ + c' • η) ψ =
      c * ivbalFlux M.gamma σ₀ ω ξ ψ + c' * ivbalFlux M.gamma σ₀ ω η ψ := by
  by_cases hψ : ivbalAdmissible M.gamma ψ
  · refine tendsto_nhds_unique ((ivbalFlux_spec M hγ σ₀ hω _ ψ).1 hψ) ?_
    have := (((ivbalFlux_spec M hγ σ₀ hω ξ ψ).1 hψ).const_mul c).add
      (((ivbalFlux_spec M hγ σ₀ hω η ψ).1 hψ).const_mul c')
    exact this.congr fun n ↦ (sgflux_pair_comb_slope M hγ σ₀ hω c c' ξ η n hψ).symm
  · simp [(ivbalFlux_spec M hγ σ₀ hω _ ψ).2 hψ]

/-- The pairing `ivbalPair` is additive in the field, for admissible fields. -/
theorem sgflux_pair_add (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) (n : ℕ) {ψ ψ' : Vec d → Vec d}
    (hψ : ivbalAdmissible M.gamma ψ) (hψ' : ivbalAdmissible M.gamma ψ') :
    ivbalPair σ₀ ω ξ n (fun x ↦ ψ x + ψ' x) = ivbalPair σ₀ ω ξ n ψ + ivbalPair σ₀ ω ξ n ψ' := by
  have hdual (φ : Vec d → Vec d) (hφ : ivbalAdmissible M.gamma φ) i : MemLp (ivbalDual ω φ i) 2 volume :=
    ivflux_memLp (ivbal_dual_admissible M hγ hω.1 hφ i).choose_spec
  have hG i : MemLp (ivbalG σ₀ ω ξ n i) 2 volume := by
    obtain ⟨A, t, -, hb⟩ := ivbal_G_bound M hγ σ₀ hω ξ
    exact ivflux_memLp (hb n i).1
  rw [ivbal_pair_eq σ₀ ω _ n _ hG (hdual _ (sgflux_admissible_add hψ hψ')), ivbal_pair_eq σ₀ ω ξ n ψ hG (hdual _ hψ),
    ivbal_pair_eq σ₀ ω ξ n ψ' hG (hdual _ hψ'), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Integrable (fun x ↦ ivbalG σ₀ ω ξ n i x * ivbalDual ω ψ i x) :=
    (hG i).integrable_mul (hdual _ hψ i)
  have h2 : Integrable (fun x ↦ ivbalG σ₀ ω ξ n i x * ivbalDual ω ψ' i x) :=
    (hG i).integrable_mul (hdual _ hψ' i)
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [ivbalDual, matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- **The flux is additive in the field** on admissible fields. -/
theorem sgflux_add_field (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) {ψ ψ' : Vec d → Vec d}
    (hψ : ivbalAdmissible M.gamma ψ) (hψ' : ivbalAdmissible M.gamma ψ') :
    ivbalFlux M.gamma σ₀ ω ξ (fun x ↦ ψ x + ψ' x) = ivbalFlux M.gamma σ₀ ω ξ ψ + ivbalFlux M.gamma σ₀ ω ξ ψ' := by
  refine tendsto_nhds_unique ((ivbalFlux_spec M hγ σ₀ hω ξ _).1 (sgflux_admissible_add hψ hψ')) ?_
  exact (((ivbalFlux_spec M hγ σ₀ hω ξ ψ).1 hψ).add ((ivbalFlux_spec M hγ σ₀ hω ξ ψ').1 hψ')).congr fun n ↦
    (sgflux_pair_add M hγ σ₀ hω ξ n hψ hψ').symm

/-- **Bilinearity of the flux** (07:196-198): on `Ω₂`, for admissible `ψ, ψ'`,
`j_{ξ+η}(ψ+ψ') = j_ξ(ψ) + j_ξ(ψ') + j_η(ψ) + j_η(ψ')`. -/
theorem sgflux_bilinear (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ η : Vec d) {ψ ψ' : Vec d → Vec d}
    (hψ : ivbalAdmissible M.gamma ψ) (hψ' : ivbalAdmissible M.gamma ψ') :
    ivbalFlux M.gamma σ₀ ω (ξ + η) (fun x ↦ ψ x + ψ' x) =
      ivbalFlux M.gamma σ₀ ω ξ ψ + ivbalFlux M.gamma σ₀ ω ξ ψ' +
        (ivbalFlux M.gamma σ₀ ω η ψ + ivbalFlux M.gamma σ₀ ω η ψ') := by
  have := sgflux_comb_slope M hγ σ₀ hω 1 1 ξ η (fun x ↦ ψ x + ψ' x)
  simp only [one_smul, one_mul] at this
  rw [this, sgflux_add_field M hγ σ₀ hω ξ hψ hψ', sgflux_add_field M hγ σ₀ hω η hψ hψ']

end IntermittentField
