module

public import MatrixChaos.Composition.Double.Coupling.NMoment
import MatrixChaos.Composition.Double.Cells.Step
import MatrixChaos.Composition.L2.Recursion
import MatrixChaos.Composition.Moments.Jets
import MatrixChaos.Composition.Moments.Steps

/-! # Two frozen-position products against each other

`Z_k = 𝒩^x_k v - 𝒩^{x'}_k v`, the difference of the Jacobian recursions of a flow driver at two
fixed positions `x`, `x'`, satisfies `Z_{k+1} = Z_k + a₁ Z_k + a₂ 𝒩^{x'}_k v` with `a₁ = b DΔV_k(x)`
and `a₂ = b (DΔV_k(x) - DΔV_k(x'))` (`sections/07-pf-composition.tex:73`: the argument of
`07-pf-composition.tex:68` with `x` in place of `p(r)`). If `E‖a₁‖² ≤ K δ_k` and `E‖a₂‖² ≤ K ε_k`,
then `E|Z_N|² ≤ C (∑ ε_k) |v|²`, with `C` depending only on `d`, `K`, `T ≥ ∑ δ_k`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Second moment of the difference of the Jacobian recursions at two fixed positions. -/
theorem exists_coupleNVec_sub_moment {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
      {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsFlowDriver P 𝓕 s₀ Λ V →
      ∀ (b : ℝ≥0 → ℝ≥0 → ℝ) (δ ε : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      (∀ k < N, 0 ≤ δ k) → (∀ k < N, 0 ≤ ε k) → ∑ k ∈ range N, δ k ≤ T →
      ∀ (x x' v : EuclideanSpace ℝ (Fin d)),
      (∀ k < N, ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) •
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (K * δ k)) →
      (∀ k < N, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) • (fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) x - fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x')‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (K * ε k)) →
      MemLp (fun ω => coupleNVec V b τ x v N ω - coupleNVec V b τ x' v N ω) 2 P ∧
      ∫ ω, ‖coupleNVec V b τ x v N ω - coupleNVec V b τ x' v N ω‖ ^ 2 ∂P ≤
        C * (∑ k ∈ range N, ε k) * ‖v‖ ^ 2 := by
  obtain ⟨CR, hCR, hrec⟩ := flowDriver_condRecursion_le (q := 2) le_rfl K T
  obtain ⟨CN, hCN, hnm⟩ := exists_coupleNVec_moment (d := d) (q := 2) le_rfl hK T
  refine ⟨CR * (K * CN), by positivity,
    fun {Ω} _ {P} _ {𝓕} {s₀} {Λ} {V} h b δ ε N τ hτ hδ hε hsum x x' v h1 h2 => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  set Nx : ℕ → Ω → EuclideanSpace ℝ (Fin d) := coupleNVec V b τ x v with hNx
  set Ny : ℕ → Ω → EuclideanSpace ℝ (Fin d) := coupleNVec V b τ x' v with hNy
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hjm (k : ℕ) (p : EuclideanSpace ℝ (Fin d)) :=
    (h.stronglyMeasurable_jets _ _ (hf k) p 0).1
  have hj0 (k : ℕ) (hk : k < N) (p : EuclideanSpace ℝ (Fin d)) :=
    (h.integral_jets_eq_zero (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 p).2.1
  -- the moments of the frozen products
  have hmom (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ N) :
      MemLp (coupleNVec V b τ y v k) 2 P ∧
        ∫ ω, ‖coupleNVec V b τ y v k ω‖ ^ 2 ∂P ≤ CN * ‖v‖ ^ 2 := by
    have hs : ∑ j ∈ range k, δ j ≤ T :=
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk)
        fun j hj _ => hδ j (mem_range.1 hj)).trans hsum
    refine hnm h b δ k τ (fun j hj => hτ j (by omega)) (fun j hj => hδ j (by omega)) hs y v
      (fun j hj m hm => ?_)
    obtain rfl : m = 2 := by rcases hm with h | h <;> exact h
    have := h1 j (by omega) y
    rwa [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  -- the two coefficients
  have hcoef (k : ℕ) (hk : k < N) (a : ℕ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc0 : 0 ≤ c) (hja : StronglyMeasurable[⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => V (τ (k + 1)) ω x - V (τ k) ω x) inferInstance] (a k))
      (hint : Integrable (a k) P) (hcen : ∫ ω, a k ω ∂P = 0)
      (hc : ∫⁻ ω, ‖a k ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal c)
      {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[𝓕 (τ k)] Y) (hYL : MemLp Y 2 P) :
      MemLp (fun ω => a k ω (Y ω)) 2 P ∧ P[fun ω => a k ω (Y ω) | 𝒢 k] =ᵐ[P] 0 ∧
      P[fun ω => ‖a k ω (Y ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[P] (fun ω => c * ‖Y ω‖ ^ 2) ∧
      ∫ ω, ‖a k ω (Y ω)‖ ^ 2 ∂P ≤ c * ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
    have hfield := h.measurable_indep_field (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
      (F := Unit) (A := fun ω _ => a k ω) (fun _ => hja.measurable)
    rw [← h𝒢 k hk] at hY
    refine coupleCoeff_apply (𝒢.le k) (hfield.1 ()) ?_ hint hcen hc0 hc hY hYL
    rw [h𝒢 k hk]
    simpa only [iSup_const] using hfield.2
  have hNxm : ∀ k < N, Measurable[𝓕 (τ k)] (Nx k) := fun k hk =>
    h.measurable_coupleNVec hτ x v k hk.le
  have hNym : ∀ k < N, Measurable[𝓕 (τ k)] (Ny k) := fun k hk =>
    h.measurable_coupleNVec hτ x' v k hk.le
  have hZm : ∀ k < N, Measurable[𝓕 (τ k)] (fun ω => Nx k ω - Ny k ω) := fun k hk =>
    (continuous_fst.sub continuous_snd).measurable.comp ((hNxm k hk).prodMk (hNym k hk))
  have hZL : ∀ k ≤ N, MemLp (fun ω => Nx k ω - Ny k ω) 2 P := fun k hk =>
    (hmom x k hk).1.sub (hmom x' k hk).1
  set a₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun k ω =>
    b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x with ha₁
  set a₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun k ω =>
    b (τ k) (τ (k + 1)) • (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x -
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x') with ha₂
  have hD := fun k (hk : k < N) => hcoef k hk a₁ (K * δ k) (mul_nonneg hK (hδ k hk))
    ((hjm k x).fun_const_smul (b (τ k) (τ (k + 1)))) ((hj0 k hk x).1.smul (b (τ k) (τ (k + 1))))
    (by simp only [ha₁, integral_smul, (hj0 k hk x).2, smul_zero]) (h1 k hk x)
    (Y := fun ω => Nx k ω - Ny k ω) (hZm k hk) (hZL k hk.le)
  have hR := fun k (hk : k < N) => hcoef k hk a₂ (K * ε k) (mul_nonneg hK (hε k hk))
    (((hjm k x).sub (hjm k x')).fun_const_smul (b (τ k) (τ (k + 1))))
    (((hj0 k hk x).1.sub (hj0 k hk x').1).smul (b (τ k) (τ (k + 1))))
    (by simp only [ha₂, integral_smul, integral_sub (hj0 k hk x).1 (hj0 k hk x').1,
      (hj0 k hk x).2, (hj0 k hk x').2, sub_zero, smul_zero]) (h2 k hk)
    (Y := Ny k) (hNym k hk) (hmom x' k hk.le).1
  have hM : 0 ≤ K * CN * ‖v‖ ^ 2 := by positivity
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have key := hrec P 𝒢 δ ε (K * CN * ‖v‖ ^ 2) N (fun k ω => Nx k ω - Ny k ω)
    (fun k ω => a₁ k ω (Nx k ω - Ny k ω)) (fun k ω => a₂ k ω (Ny k ω)) hδ hsum hε hM
    (fun ω => by simp [hNx, hNy, coupleNVec])
    (fun k hk ω => by
      simp only [hNx, hNy, coupleNVec, ha₁, ha₂, smul_apply, sub_apply, map_sub]
      module)
    (fun k hk => by rw [h𝒢 k hk]; exact (hZm k hk).stronglyMeasurable)
    (fun k hk => by simpa using (hD k hk).1) (fun k hk => by simpa using (hR k hk).1)
    (fun k hk => (hD k hk).2.1) (fun k hk => (hR k hk).2.1) (fun k hk => (hD k hk).2.2.1)
    (fun k hk => by simpa [Real.rpow_two] using (hD k hk).2.2.1)
    (fun k hk => by
      have := (hR k hk).2.2.2
      simp only [Real.rpow_two, h22, Real.rpow_one]
      calc _ ≤ K * ε k * ∫ ω, ‖Ny k ω‖ ^ 2 ∂P := this
        _ ≤ K * ε k * (CN * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hmom x' k hk.le).2 (mul_nonneg hK (hε k hk))
        _ = _ := by ring)
  refine ⟨by simpa using key.1, ?_⟩
  have := key.2
  simp only [Real.rpow_two, h22, Real.rpow_one] at this
  exact this.trans (le_of_eq (by ring))

end MatrixChaos
