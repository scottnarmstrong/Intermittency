module

public import AnomalousScaling.Root.Threshold.Rare
import AnomalousScaling.Common.Range.Arithmetic

/-!
# Root expansion of the exceptional term

Apply the threshold lemma to the grid maximum divided by the square root
of the block length, with the correspondingly rescaled threshold.
-/

public section

open MeasureTheory
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The exceptional contribution in AZ 13:425 is bounded by an expansion
of degree (3N + d_Phi) whose norm is at most (gamma^{10}). -/
theorem exists_oneShell_rare_expansion {κ s₀ Estar C : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hC : 1 ≤ C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom ι κ' : Type} {m : MeasurableSpace Ω} [Countable ι] [Countable κ']
        {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω}
        (_hout : outside ≤ m),
      ∀ {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Φ S : Ω → ℝ≥0∞}
        (EY : Expansion ι μ outside ce error Y) (EΦ : Expansion κ' μ outside ce error Φ)
        {dΦ aΦ : ℕ}, (∀ i, (EY.index i).Admissible 3 0) →
        (∀ i, (EΦ.index i).Admissible dΦ aΦ) →
      ∀ {E δ : ℝ}, 0 ≤ E → E ≤ Estar → 0 < δ →
        ∀ {Bad : Set Ω}, (∀ᵐ ω ∂μ, ω ∈ Bad → ENNReal.ofReal δ < Y ω) →
        (S ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal (Real.exp (E * h)) * Φ ω) →
        Measurable[m] Y → Measurable[m] Φ →
        ∃ (B : Ω → ℝ≥0∞)
          (EB : Expansion (κ' × Expansion.PowerIndex ι (N - 1)) μ outside ce error B),
          Measurable[m] B ∧ (Bad.indicator S ≤ᵐ[μ] B) ∧
          (∀ i, (EB.index i).Admissible (N * 3 + dΦ) aΦ) ∧
          ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
            EΦ.norm CX rad (2 * q) ≤ ENNReal.ofReal C →
            (ENNReal.ofReal (Real.sqrt (h : ℝ)))⁻¹ * EY.norm CX rad (2 * N * q) ≤
              ENNReal.ofReal (C * Real.sqrt (p * γ)) →
            (h : ℝ) ^ (-C) ≤ δ / Real.sqrt (h : ℝ) →
            EB.norm CX rad q ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨γ₀, hγ₀, hγ₀256, H⟩ := exists_threshold_rare hκ hNs hN4 hC
  refine ⟨γ₀, hγ₀, hγ₀256, ?_⟩
  intro c γ p hc hr h hh Ω Atom ι κ' m _ _ μ _ outside hout ce error Y Φ S EY EΦ
    dΦ aΦ hY hΦ E δ hE hEst hδ Bad hBad hS hYm hΦm
  have hh0 : 0 < (h : ℝ) := Nat.cast_pos.2
    ((by decide : 0 < 4).trans_le (Range.four_le_block_length hr.1 (hr.2.1.trans hγ₀256) hκ hh))
  have hsqrt := Real.sqrt_pos.2 hh0
  let b := (ENNReal.ofReal (Real.sqrt (h : ℝ)))⁻¹
  let Y' := fun ω ↦ b * Y ω
  let EY' := EY.mulOutside (Z := fun _ ↦ b) measurable_const
  let t := δ / Real.sqrt (h : ℝ)
  have ht : 0 < t := div_pos hδ hsqrt
  let A := ENNReal.ofReal (Real.exp (E * h) * (t ^ N)⁻¹)
  let B := fun ω ↦ A * (Φ ω * Y' ω ^ N)
  have hcap : ∀ ω : Ω, (fun _ ↦ ENNReal.ofReal (Real.exp (E * h))) ω ≤
      ENNReal.ofReal (Real.exp (E * h)) := fun _ ↦ le_rfl
  obtain ⟨Hpoint, F, hF, Hnorm⟩ := H c γ p hc hr h hh hout EY' EΦ hY hΦ E t hE hEst ht hcap
  have hb₀ : b ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hbT : b ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hsqrt).ne'
  refine ⟨B, F, ?_, ?_, hF, ?_⟩
  · exact (hΦm.mul (((measurable_const (a := b)).mul hYm).pow_const (N : ℕ))).const_mul A
  · filter_upwards [hBad, hS] with ω hBadω hSω
    by_cases hw : ω ∈ Bad
    · have hlt : ENNReal.ofReal t < Y' ω := by
        dsimp only [t, Y', b]
        rw [ENNReal.ofReal_div_of_pos hsqrt, div_eq_mul_inv, mul_comm (ENNReal.ofReal δ)]
        exact ENNReal.mul_lt_mul_right hb₀ hbT (hBadω hw)
      have H := Hpoint Set.univ ω
      have hmem : ω ∈ {z | ENNReal.ofReal t < b * Y z} := hlt
      rw [Set.inter_univ, Set.indicator_of_mem hmem] at H
      rw [Set.indicator_of_mem hw]
      exact hSω.trans H
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  · intro CX rad q hq hqt hnΦ hnY htq
    refine Hnorm CX rad q hq hqt hnΦ (Or.inl ⟨?_, htq⟩)
    exact (EY.norm_mulOutside_const_le hout b CX rad _).trans hnY

end AnomalousScaling.FirstOrder
