module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Composition.Double.Coupling.Seq
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Recursion
import MatrixChaos.Composition.Moments.Steps

/-! # Positions with decaying step variances

For the Euler scheme of a flow driver whose step `b_k ΔV_k(y)` has moments of order `2` and `q`
bounded by `K δ_k^{m/2}` at every point `y`, the displacement satisfies `E|p_N - x|^q ≤ C (∑ δ_k)^{q/2}`.
The constant depends on `K` and the total `T ≥ ∑ δ_k`, not on the horizon; the variances `δ_k` may
decay (`sections/07-pf-composition.tex:68`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The displacement of the Euler scheme, with given step variances: `C` depends only on `d`, `q`,
`K` and `T`. -/
theorem exists_couplePos_moment {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
      {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsFlowDriver P 𝓕 s₀ Λ V → ∀ (b : ℝ≥0 → ℝ≥0 → ℝ) (δ : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ range N, δ k ≤ T → ∀ x : EuclideanSpace ℝ (Fin d),
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = q → ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) •
          (V (τ (k + 1)) ω y - V (τ k) ω y)‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2))) →
      MemLp (fun ω => flowEuler V b ((List.range (N + 1)).map τ) ω x - x) q P ∧
      ∫ ω, ‖flowEuler V b ((List.range (N + 1)).map τ) ω x - x‖ ^ q ∂P ≤
        C * (∑ k ∈ range N, δ k) ^ ((q : ℝ) / 2) := by
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le_uniform (F := EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin d)) d hq (K := K) hK T
  refine ⟨C, hC, fun {Ω} _ {P} _ {𝓕} {s₀} {Λ} {V} h b δ N τ hτ hδ hsum x hmom => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => flowEuler V b ((List.range (k + 1)).map τ) ω x with hXdef
  have hX : ∀ k < N, Measurable[𝓕 (τ k)] (X k) := fun k hk =>
    h.measurable_flowEuler_steps hτ x k hk.le
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ k hk).1 (hτ k hk).2.1
    (hτ k hk).2.2 (A := fun ω y => V (τ (k + 1)) ω y - V (τ k) ω y)
    (fun y => (hf k y).measurable)
  have hcont : ∀ k ω, Continuous fun y => V (τ (k + 1)) ω y - V (τ k) ω y := fun k ω =>
    (h.contDiff_increment _ _ ω).continuous
  have hq0 : q ≠ 0 := by omega
  have key := hrec P 𝒢 δ N X (fun k ω y => V (τ (k + 1)) ω y - V (τ k) ω y) (fun y => y - x)
    (fun k _ => b (τ k) (τ (k + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    (fun k ω => X k ω - x) (fun _ _ => 1) 1 hδ hsum
    (continuous_id.sub continuous_const) (fun _ _ => continuous_const)
    (fun k hk => by rw [h𝒢 k hk]; exact hX k hk)
    (fun k _ => hcont k) (fun k hk => (hfield k hk).1)
    (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk y => (h.integral_jets_eq_zero (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y).1)
    (fun _ _ _ => rfl)
    (fun k _ ω => by
      simp only [hXdef, flowEuler_map_range_succ, Function.comp_apply, flowStep, smul_apply,
        ContinuousLinearMap.id_apply]
      abel)
    (by
      have e : (fun ω => X 0 ω - x) = fun _ => 0 := funext fun _ => sub_self x
      rw [e]
      exact MemLp.zero)
    (fun _ _ => measurable_const) (fun _ _ _ => zero_le_one) (fun _ _ => integrable_const _)
    (fun _ _ => by simp)
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      have hJ := h.enorm_field_bound hu huu' hu'
        (A := fun ω y => b (τ k) (τ (k + 1)) • (V (τ (k + 1)) ω y - V (τ k) ω y))
        (fun y => ((hf k y).measurable).fun_const_smul _)
        (fun ω => (hcont k ω).const_smul (b (τ k) (τ (k + 1)))) (m := m)
        (w := fun _ => ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2))) (fun y => hmom k hk m hm y)
        (hX k hk)
      refine (hJ.2 H hH).trans (lintegral_mono fun ω => ?_)
      have hm0 : m ≠ 0 := by omega
      simp only [enorm_one, one_pow]
      gcongr
      exact le_mul_of_one_le_right' le_add_self)
  refine ⟨key.1, key.2.trans ?_⟩
  have e : ∫ ω, ‖X 0 ω - x‖ ^ q ∂P = 0 := by
    have : ∀ ω, X 0 ω = x := fun _ => rfl
    simp [this, hq0]
  rw [e, zero_add, mul_one]

end MatrixChaos
