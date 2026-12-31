module

public import MatrixChaos.Composition.Double.Coupling.Seq
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Position
import MatrixChaos.Composition.Moments.Recursion
import MatrixChaos.Composition.Moments.Steps

/-! # Moments of the Euler product at a fixed position

The recursion `N_{k+1} v = N_k v + b_k DΔV_k(x) N_k v` has conditional moments
`E[‖b_k DΔV_k(x) N_k v‖^m | 𝓕_k] ≤ K δ_k^{m/2} ‖N_k v‖^m`, so `E‖N_N v‖^q ≤ C ‖v‖^q` with `C` depending
only on `q`, `K` and the total time `T ≥ ∑ δ_k` (`sections/07-pf-composition.tex:68`,
`E[|N(r)|_F⁴] ≤ d² e^{6Λ}`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The moments of the Euler product at a fixed position: `C` depends only on `d`, `q`, `K`
and `T`. -/
theorem exists_coupleNVec_moment {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
      {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsFlowDriver P 𝓕 s₀ Λ V → ∀ (b : ℝ≥0 → ℝ≥0 → ℝ) (δ : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ range N, δ k ≤ T →
      ∀ x v : EuclideanSpace ℝ (Fin d),
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = q → ∫⁻ ω, ‖b (τ k) (τ (k + 1)) •
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2))) →
      MemLp (coupleNVec V b τ x v N) q P ∧
      ∫ ω, ‖coupleNVec V b τ x v N ω‖ ^ q ∂P ≤ C * ‖v‖ ^ q := by
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le_uniform (F := EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) d hq (K := K) hK T
  refine ⟨C, hC, fun {Ω} _ {P} _ {𝓕} {s₀} {Λ} {V} h b δ N τ hτ hδ hsum x v hmom => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  set Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := coupleNVec V b τ x v with hZdef
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hA (k : ℕ) (hk : k < N) :
      ∀ y : EuclideanSpace ℝ (Fin d), Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => V (τ (k + 1)) ω x - V (τ k) ω x) inferInstance]
        fun ω => b (τ k) (τ (k + 1)) •
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x := fun y =>
    ((h.stronglyMeasurable_jets _ _ (hf k) x 0).1.measurable).fun_const_smul _
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ k hk).1 (hτ k hk).2.1
    (hτ k hk).2.2 (F := EuclideanSpace ℝ (Fin d))
    (A := fun ω (_ : EuclideanSpace ℝ (Fin d)) => b (τ k) (τ (k + 1)) •
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x) (hA k hk)
  have hcont (k : ℕ) (ω : Ω) : Continuous fun _ : EuclideanSpace ℝ (Fin d) =>
      b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x :=
    continuous_const
  have hZm (k : ℕ) (hk : k < N) : Measurable[𝒢 k] (Z k) := by
    rw [h𝒢 k hk]
    exact h.measurable_coupleNVec hτ x v k hk.le
  have hZm' (k : ℕ) (hk : k < N) : Measurable[𝓕 (τ k)] (Z k) :=
    h.measurable_coupleNVec hτ x v k hk.le
  have hq0 : q ≠ 0 := by omega
  have key := hrec P 𝒢 δ N Z (fun k ω (_ : EuclideanSpace ℝ (Fin d)) => b (τ k) (τ (k + 1)) •
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x) id
    (fun k y => ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y) Z (fun _ _ => 0) 0 hδ hsum
    continuous_id (fun _ _ => by fun_prop) hZm (fun k _ => hcont k)
    (fun k hk y => (hfield k hk).1 y) (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk y => by
      have hj := (h.integral_jets_eq_zero (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 x).2.1
      exact ⟨Integrable.smul (b (τ k) (τ (k + 1))) hj.1, by rw [integral_smul, hj.2, smul_zero]⟩)
    (fun _ _ _ => rfl) (fun k _ ω => by simp [hZdef, coupleNVec]) (memLp_const v)
    (fun _ _ => measurable_const) (fun _ _ _ => le_rfl) (fun _ _ => integrable_const _)
    (fun _ _ => by simp [hq0])
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      have hm0 : m ≠ 0 := by omega
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      have hJ := h.enorm_field_bound hu huu' hu'
        (A := fun ω (_ : EuclideanSpace ℝ (Fin d)) => b (τ k) (τ (k + 1)) •
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x) (hA k hk)
        (fun ω => continuous_const) (m := m)
        (w := fun _ => ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2))) (fun y => hmom k hk m hm)
        (Y := Z k) (hZm' k hk)
      have hzz : Measurable[𝓕 (τ k)] (fun ω => ‖Z k ω‖ₑ ^ m) :=
        ((ENNReal.continuous_pow m).measurable.comp
          (continuous_enorm.measurable.comp (hZm' k hk)))
      have h2 := hJ.2 (fun ω => H ω * ‖Z k ω‖ₑ ^ m)
        (Measurable.mul (m := 𝓕 (τ k)) hH hzz)
      refine le_trans (lintegral_mono fun ω => ?_) (h2.trans (le_of_eq ?_))
      · show H ω * ‖(b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x)
          (Z k ω)‖ₑ ^ m ≤ _
        calc _ ≤ H ω * (‖b (τ k) (τ (k + 1)) •
              fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x‖ₑ * ‖Z k ω‖ₑ) ^ m := by
              gcongr
              exact ContinuousLinearMap.le_opENorm _ _
          _ = _ := by rw [mul_pow]; ring
      · refine lintegral_congr fun ω => ?_
        simp [hm0]
        ring)
  refine ⟨key.1, key.2.trans ?_⟩
  have e : ∫ ω, ‖Z 0 ω‖ ^ q ∂P = ‖v‖ ^ q := by simp [hZdef, coupleNVec]
  rw [e]
  simp

end MatrixChaos
