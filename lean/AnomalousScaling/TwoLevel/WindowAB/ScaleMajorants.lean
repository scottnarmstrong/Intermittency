module

public import AnomalousScaling.TwoLevel.WindowAB.Majorant

/-!
# Norms of the affine-window majorants

A single threshold test on the rescaled sum of the comparison errors bounds
the exceptional part. The weighted sum for the good part can use the unit
weights of (Y^\natural), or the geometric weights of (Y^\vartheta).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

open AnomalousScaling.Root.Algebra

/-- The window majorant with a deterministic top weight, a weighted sum of
errors, and an exceptional term determined by the unweighted sum. -/
@[expose] noncomputable def affineWindowMajorant {Ω K : Type*} (I : Finset K)
    (ε : K → Ω → ℝ≥0∞) (χ : Ω → ℝ≥0∞) (w : K → ℝ≥0∞)
    (C v α τ cap : ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  C * (v * χ ω + (1 + χ ω) * (∑ k ∈ I, w k * ε k ω) +
    if τ < ∑ k ∈ I, α * ε k ω then cap * χ ω else 0)

private theorem windowAB_majorant_norm_bound {a b C v W t : ℝ≥0∞}
    (ha : a ≤ 1) (hv : v ≤ 1) (ht : t ≤ a) :
    C * (v * a + (W * b + a * (W * b)) + t) ≤ C * (2 * a + 2 * W * b) := by
  apply mul_le_mul' le_rfl
  calc
    _ ≤ 1 * a + (W * b + 1 * (W * b)) + a :=
      add_le_add (add_le_add (mul_le_mul' hv le_rfl)
        (add_le_add le_rfl (mul_le_mul' ha le_rfl))) ht
    _ = _ := by ring

/-- Expansion bounds for both choices of weight in the affine-window
majorant. The threshold is applied once to the rescaled sum, so its
degree is independent of the number of scales. -/
theorem exists_two_window_scale_majorant_expansion {κ s₀ Estar B : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hN : 1 ≤ N) (hB : 1 ≤ B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom K ιχ : Type} {m : MeasurableSpace Ω} [Countable ιχ]
        {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω},
        outside ≤ m →
      ∀ {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {χ : Ω → ℝ≥0∞}
        (Eχ : Expansion ιχ μ outside ce error χ) (I : Finset K) (ε : K → Ω → ℝ≥0∞)
        (CX : ℝ) (rad : ℕ → ℝ≥0∞) (Q a b : ℝ≥0∞),
        Q ≠ ⊤ → a ≤ 1 → ENNReal.ofReal (γ ^ 10) ≤ a →
        (∀ j, (Eχ.index j).Admissible 96 0) →
        (∀ q ∈ Set.Icc 1 (2 * Q), Eχ.norm CX rad q ≤ a) →
        (∀ k ∈ I, ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ E : Expansion ι μ outside ce error (ε k),
            (∀ j, (E.index j).Admissible 3 0) ∧
            ∀ q ∈ Set.Icc 1 (2 * N * Q), E.norm CX rad q ≤ b) →
        ∀ E t : ℝ, 0 ≤ E → E ≤ Estar → 0 < t → (h : ℝ) ^ (-B) ≤ t →
        ∀ α : ℝ≥0∞, ((I.card : ℝ≥0∞) * α) * b ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) →
        ∀ (C v : ℝ≥0∞) (w : K → ℝ≥0∞), v ≤ 1 →
        ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ F : Expansion ι μ outside ce error
            (affineWindowMajorant I ε χ w C v α (ENNReal.ofReal t) (ENNReal.ofReal (Real.exp (E * h)))),
            (∀ j, (F.index j).Admissible (3 * N + 96) 0) ∧
            ∀ q ∈ Set.Icc 1 Q,
              F.norm CX rad q ≤ C * (2 * a + 2 * (∑ k ∈ I, w k) * b) := by
  obtain ⟨γ₀, hγ₀, hγ₀max, HF⟩ := exists_two_window_exception_expansion hκ hNs hN4 hB
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro c γ p hc hr h hh Ω Atom K ιχ m hιχ μ hμ outside hout ce error χ Eχ I ε CX rad Q a b hQ
    ha hta hχ hχn hε E t hE hEs ht htB α hα C v w hv
  classical
  let bound := fun (_ : K) (q : ℝ≥0∞) ↦ if q ∈ Set.Icc 1 (2 * N * Q) then b else ⊤
  have Hε (k) (hk : k ∈ I) : ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
      ∃ Ek : Expansion ι μ outside ce error (ε k),
        (∀ j, (Ek.index j).Admissible 3 0) ∧ ∀ q, Ek.norm CX rad q ≤ bound k q := by
    obtain ⟨ι, hι, Ek, hEk, hEn⟩ := hε k hk
    refine ⟨ι, hι, Ek, hEk, fun q ↦ ?_⟩
    by_cases hq : q ∈ Set.Icc 1 (2 * N * Q)
    · simpa only [bound, ite_eq_left hq] using hEn q hq
    · simp only [bound, ite_eq_right hq, le_top]
  obtain ⟨ιY, hιY, EY, hY, hYn⟩ := exists_two_window_weighted_sum hout I ε (fun _ ↦ α) CX rad bound Hε
  obtain ⟨ιS, hιS, ES, hS, hSn⟩ := exists_two_window_weighted_sum hout I ε w CX rad bound Hε
  let : Countable ιY := hιY
  let : Countable ιS := hιS
  have hN' : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  obtain ⟨ET, hT, hTn⟩ := HF c γ p hc hr h hh hout EY Eχ hY hχ E t hE hEs ht htB
  obtain ⟨F, hF, hFn⟩ := exists_two_window_majorant_expansion hout Eχ ES ET hχ hS hT C v
  let G : Expansion _ μ outside ce error
      (affineWindowMajorant I ε χ w C v α (ENNReal.ofReal t) (ENNReal.ofReal (Real.exp (E * h)))) :=
    ⟨F.coeff, F.measurable_coeff, F.index, by
      simpa only [affineWindowMajorant, Set.indicator, Set.mem_ofPred_eq] using F.dominates⟩
  refine ⟨_, inferInstance, G, fun j ↦ ?_, ?_⟩
  · have hd : max (96 + 3) (N * 3 + 96) = 3 * N + 96 := by omega
    exact hd ▸ hF j
  intro q hq
  have hqt := ne_top_of_le_ne_top hQ hq.2
  have h2q : 2 * q ∈ Set.Icc 1 (2 * Q) :=
    ⟨hq.1.trans (le_mul_of_one_le_left' (by norm_num)), mul_le_mul' le_rfl hq.2⟩
  have hnq : 2 * N * q ∈ Set.Icc 1 (2 * N * Q) := by
    refine ⟨?_, mul_le_mul' le_rfl hq.2⟩
    have h2N : (1 : ℝ≥0∞) ≤ 2 * N := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans
      (le_mul_of_one_le_right' hN')
    exact hq.1.trans (le_mul_of_one_le_left' h2N)
  have hlo : q ∈ Set.Icc 1 (2 * Q) :=
    ⟨hq.1, hq.2.trans (le_mul_of_one_le_left' (by norm_num))⟩
  have h2NQ : 2 * Q ≤ 2 * N * Q :=
    mul_le_mul' (le_mul_of_one_le_right' hN') le_rfl
  have hSq (r : ℝ≥0∞) (hr : r ∈ Set.Icc 1 (2 * N * Q)) :
      ES.norm CX rad r ≤ (∑ k ∈ I, w k) * b := by
    simpa only [bound, ite_eq_left hr, Finset.sum_mul] using hSn r
  have hYq : EY.norm CX rad (2 * N * q) ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) := by
    refine (hYn _).trans ?_
    simp only [bound, ite_eq_left hnq, Finset.sum_const, nsmul_eq_mul]
    exact (mul_assoc _ _ _).symm.le.trans hα
  have haq : Eχ.norm CX rad (2 * q) ≤ ENNReal.ofReal B := by
    refine (hχn _ h2q).trans (ha.trans ?_)
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hB
  have hrare := (hTn CX rad q hq.1 hqt haq hYq).trans hta
  change F.norm CX rad q ≤ _
  refine (hFn CX rad q hq.1 hqt).trans ?_
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl (hχn _ hlo))
    (add_le_add (hSq _ ⟨hq.1, hlo.2.trans h2NQ⟩)
      (mul_le_mul' (hχn _ h2q) (hSq _ ⟨h2q.1, h2q.2.trans h2NQ⟩)))) hrare)).trans ?_
  exact windowAB_majorant_norm_bound ha hv le_rfl

end AnomalousScaling.TwoLevel
