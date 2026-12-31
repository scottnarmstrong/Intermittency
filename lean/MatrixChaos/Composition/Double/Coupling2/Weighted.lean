module

public import MatrixChaos.Composition.Double.Coupling.Difference
public import MatrixChaos.Composition.Double.Coupling.NMoment
public import MatrixChaos.Composition.Double.Coupling.Position
import MatrixChaos.Composition.Double.Coupling.Forcing

/-! # The discrete backward Gronwall estimate with a position-dependent weight

The Cauchy–Schwarz step in the forcing term, `sections/07-pf-composition.tex:68`, is taken with a
weight depending on `k` (equal weights lose the decay `ρ_k² ∑_{j<k} ε_j ≲ γ`): a bound
`∑_{j<k} ε_j ≤ σ_k` and `ρ_k² σ_k |v|² ≤ M` give `E|𝒥_N v - 𝒩_N v|² ≤ C (∑ δ) M`, with `C` depending
only on `d`, `K` and `T`, not on the probability space or the driver.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem couple_weight_arith {r S V v σ CP CN Cm M : ℝ} (hr : 0 ≤ r) (hv : 0 < v)
    (hσ : 0 < σ) (hP : 0 ≤ CP) (hCP : CP ≤ Cm) (hCN : CN ≤ Cm)
    (hS : S ≤ CP * σ ^ 2) (hV : V ≤ CN * v ^ 2) (hM : r * σ * v ≤ M) :
    r * ((v / σ) * S + V / (v / σ)) / 2 ≤ Cm * M := by
  have hCm : 0 ≤ Cm := hP.trans hCP
  have h1 : (v / σ) * S ≤ Cm * (σ * v) := by
    calc (v / σ) * S ≤ (v / σ) * (CP * σ ^ 2) := by gcongr
      _ = CP * (σ * v) := by field_simp
      _ ≤ Cm * (σ * v) := by gcongr
  have h2 : V / (v / σ) ≤ Cm * (σ * v) := by
    calc V / (v / σ) ≤ CN * v ^ 2 / (v / σ) := by gcongr
      _ = CN * (σ * v) := by field_simp
      _ ≤ Cm * (σ * v) := by gcongr
  have h3 : r * ((v / σ) * S + V / (v / σ)) / 2 ≤ r * (Cm * (σ * v)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hr
    nlinarith
  calc _ ≤ r * (Cm * (σ * v)) := h3
    _ = Cm * (r * σ * v) := by ring
    _ ≤ Cm * M := by gcongr

/-- The discrete Gronwall estimate for the Jacobian against the frozen-position product, with a
position-dependent Young weight: `σ k` bounds the accumulated variance `∑_{j<k} ε_j`. -/
theorem exists_coupleEuler_diff_weighted {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
      {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsFlowDriver P 𝓕 s₀ Λ V → ∀ (b : ℝ≥0 → ℝ≥0 → ℝ) (δ ε ρ σ : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      (∀ k < N, 0 ≤ δ k) → (∀ k < N, 0 ≤ ε k) → (∀ k < N, 0 ≤ ρ k) →
      ∑ k ∈ range N, δ k ≤ T → ∑ k ∈ range N, ε k ≤ T →
      ∀ (x v : EuclideanSpace ℝ (Fin d)), v ≠ 0 → ∀ (M : ℝ),
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = 4 → ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) •
          (V (τ (k + 1)) ω y - V (τ k) ω y)‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (K * ε k ^ ((m : ℝ) / 2))) →
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = 4 → ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) •
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2))) →
      (∀ k < N, ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) • (fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) y - fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (K * δ k * (ρ k * ‖y - x‖) ^ 2)) →
      (∀ k < N, 0 < σ k ∧ ∑ j ∈ range k, ε j ≤ σ k ∧ ρ k ^ 2 * σ k * ‖v‖ ^ 2 ≤ M) →
      MemLp (fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v -
        coupleNVec V b τ x v N ω) 2 P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v -
        coupleNVec V b τ x v N ω‖ ^ 2 ∂P ≤ C * (∑ k ∈ range N, δ k) * M := by
  obtain ⟨CP, hCP, hpos⟩ := exists_couplePos_moment (d := d) (q := 4) (by norm_num) hK T
  obtain ⟨CN, hCN, hnm⟩ := exists_coupleNVec_moment (d := d) (q := 4) (by norm_num) hK T
  obtain ⟨CD, hCD, hdiff⟩ := exists_coupleDiff_moment (d := d) hK T
  set Cm := max CP CN with hCm
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hCP
  refine ⟨CD * Cm, mul_nonneg hCD hCm0,
    fun {Ω} _ {P} _ {𝓕} {s₀} {Λ} {V} h b δ ε ρ σ N τ hτ hδ hε hρ hsδ hsε x v hv M H1 H2 H3 hσ => ?_⟩
  have hsub : ∀ (f : ℕ → ℝ), (∀ k < N, 0 ≤ f k) → ∑ k ∈ range N, f k ≤ T → ∀ k < N,
      ∑ j ∈ range k, f j ≤ T := fun f hf hs k hk =>
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk.le)
      fun j hj _ => hf j (mem_range.1 hj)).trans hs
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hg : ∀ k < N, Integrable (fun ω => (ρ k * ‖flowEuler V b ((List.range (k + 1)).map τ) ω x -
        x‖ * ‖coupleNVec V b τ x v k ω‖) ^ 2) P ∧
      ∫ ω, (ρ k * ‖flowEuler V b ((List.range (k + 1)).map τ) ω x - x‖ *
        ‖coupleNVec V b τ x v k ω‖) ^ 2 ∂P ≤ Cm * M := by
    intro k hk
    obtain ⟨hσ0, hσk, hσM⟩ := hσ k hk
    have hP := hpos h b ε k τ (fun j hj => hτ j (by omega)) (fun j hj => hε j (by omega))
      (hsub ε hε hsε k hk) x (fun j hj m hm y => H1 j (by omega) m hm y)
    have hNn := hnm h b δ k τ (fun j hj => hτ j (by omega)) (fun j hj => hδ j (by omega))
      (hsub δ hδ hsδ k hk) x v (fun j hj m hm => H2 j (by omega) m hm x)
    obtain ⟨hi, hb⟩ := couple_forcing_sq_le hP.1 hNn.1 (ρ k) (div_pos (sq_pos_of_pos hvpos) hσ0)
    refine ⟨hi, hb.trans ?_⟩
    rw [show (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hP
    have hS : ∫ ω, ‖flowEuler V b ((List.range (k + 1)).map τ) ω x - x‖ ^ 4 ∂P ≤ CP * σ k ^ 2 :=
      hP.2.trans (by
        have : 0 ≤ ∑ j ∈ range k, ε j := sum_nonneg fun j hj => hε j (by have := mem_range.1 hj; omega)
        gcongr)
    have hN4 : ∫ ω, ‖coupleNVec V b τ x v k ω‖ ^ 4 ∂P ≤ CN * (‖v‖ ^ 2) ^ 2 :=
      hNn.2.trans_eq (by ring)
    have hr : 0 ≤ ρ k ^ 2 := sq_nonneg _
    have := couple_weight_arith (r := ρ k ^ 2) (v := ‖v‖ ^ 2) (σ := σ k) (CP := CP) (CN := CN)
      (Cm := Cm) (M := M) hr (by positivity) hσ0 hCP
      (le_max_left _ _) (le_max_right _ _) hS hN4 (by nlinarith [hσM])
    simpa [div_div_eq_mul_div] using this
  obtain ⟨hm, hint⟩ := hdiff h b δ ρ N τ hτ hδ hρ hsδ x v (Cm * M)
    (fun k hk y => by
      have := H2 k hk 2 (Or.inl rfl) y
      rwa [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at this)
    H3 hg
  exact ⟨hm, hint.trans (le_of_eq (by ring))⟩

end MatrixChaos
