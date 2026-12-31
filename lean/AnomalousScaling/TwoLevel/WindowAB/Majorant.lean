module

public import AnomalousScaling.Root.CountBC.SumExpansion
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Root.Threshold.Rare

/-!
# Expansion estimates for window majorants

A weighted sum of comparison errors uses the same weighted sum of expansion
norms. A window majorant consists of the top defect, the weighted error
multiplied by one plus the defect, and an exceptional term.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

open AnomalousScaling.Root.Algebra

/-- Form the weighted sum used in (09:279–281) with nonnegative deterministic
weights. Each summand keeps its degree and rate. -/
theorem exists_two_window_weighted_sum {Ω Atom K : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    (S : Finset K) (Y : K → Ω → ℝ≥0∞) (weight : K → ℝ≥0∞) {D a : ℕ} (CX : ℝ)
    (rad : ℕ → ℝ≥0∞) (bound : K → ℝ≥0∞ → ℝ≥0∞)
    (h : ∀ k ∈ S, ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion ι μ outside ce error (Y k),
        (∀ j, (E.index j).Admissible D a) ∧ ∀ q, E.norm CX rad q ≤ bound k q) :
    ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion ι μ outside ce error (fun ω ↦ ∑ k ∈ S, weight k * Y k ω),
        (∀ j, (E.index j).Admissible D a) ∧
        ∀ q, E.norm CX rad q ≤ ∑ k ∈ S, weight k * bound k q := by
  refine Expansion.exists_finset_sum S (fun k ω ↦ weight k * Y k ω) CX rad
    (fun k q ↦ weight k * bound k q) ?_
  intro k hk
  obtain ⟨ι, hι, E, hEd, hEn⟩ := h k hk
  exact ⟨ι, hι, E.mulOutside measurable_const, hEd, fun q ↦
    (E.norm_mulOutside_const_le hout (weight k) CX rad q).trans (mul_le_mul' le_rfl (hEn q))⟩

/-- The good-event contribution plus the exceptional term, as in
(09:279–281). The expansion and the norm inequality use the same summation
indices for all orders. -/
theorem exists_two_window_majorant_expansion {Ω Atom ιχ ιS ιT : Type*} {m : MeasurableSpace Ω}
    [Countable ιχ] [Countable ιS] [Countable ιT] {μ : @Measure Ω m} {outside : MeasurableSpace Ω}
    (hout : outside ≤ m) {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {χ S T : Ω → ℝ≥0∞} (Eχ : Expansion ιχ μ outside ce error χ)
    (ES : Expansion ιS μ outside ce error S) (ET : Expansion ιT μ outside ce error T)
    {dχ dS dT : ℕ} (hχ : ∀ j, (Eχ.index j).Admissible dχ 0)
    (hS : ∀ j, (ES.index j).Admissible dS 0) (hT : ∀ j, (ET.index j).Admissible dT 0)
    (C v : ℝ≥0∞) :
    ∃ F : Expansion ((ιχ ⊕ (ιS ⊕ ιχ × ιS)) ⊕ ιT) μ outside ce error
        (fun ω ↦ C * (v * χ ω + (1 + χ ω) * S ω + T ω)),
      (∀ j, (F.index j).Admissible (max (dχ + dS) dT) 0) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
        F.norm CX rad q ≤
          C * (v * Eχ.norm CX rad q + (ES.norm CX rad q +
            Eχ.norm CX rad (2 * q) * ES.norm CX rad (2 * q)) + ET.norm CX rad q) := by
  let L := Eχ.mulOutside (Z := fun _ ↦ v) measurable_const
  let P := Eχ.mul ES le_rfl le_rfl
  let G := ((L.add (ES.add P)).add ET).mulOutside (Z := fun _ ↦ C) measurable_const
  let F : Expansion ((ιχ ⊕ (ιS ⊕ ιχ × ιS)) ⊕ ιT) μ outside ce error
      (fun ω ↦ C * (v * χ ω + (1 + χ ω) * S ω + T ω)) :=
    ⟨G.coeff, G.measurable_coeff, G.index, by
      simpa only [add_mul, one_mul] using G.dominates⟩
  have hP (j : ιχ × ιS) : (P.index j).Admissible (max (dχ + dS) dT) 0 :=
    Eχ.admissible_mul ES le_rfl le_rfl
      ((add_le_add (hχ j.1).1 (hS j.2).1).trans (le_max_left _ _))
      (add_le_add (hχ j.1).2.1 (hS j.2).2.1)
      (hχ j.1).2.2 (hS j.2).2.2
  have hχ' (j : ιχ) : (L.index j).Admissible (max (dχ + dS) dT) 0 :=
    ⟨(hχ j).1.trans (by omega), (hχ j).2⟩
  have hS' (j : ιS) : (ES.index j).Admissible (max (dχ + dS) dT) 0 :=
    ⟨(hS j).1.trans (by omega), (hS j).2⟩
  have hT' (j : ιT) : (ET.index j).Admissible (max (dχ + dS) dT) 0 :=
    ⟨(hT j).1.trans (le_max_right _ _), (hT j).2⟩
  refine ⟨F, (L.add (ES.add P)).admissible_add ET
    (L.admissible_add (ES.add P) hχ' (ES.admissible_add P hS' hP)) hT', ?_⟩
  intro CX rad q hq hqt
  change G.norm CX rad q ≤ _
  refine (((L.add (ES.add P)).add ET).norm_mulOutside_const_le hout C CX rad q).trans ?_
  rw [(L.add (ES.add P)).norm_add ET, L.norm_add, ES.norm_add]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add (Eχ.norm_mulOutside_const_le hout v CX rad q)
    (add_le_add le_rfl (Eχ.norm_mul_le ES le_rfl le_rfl hout CX rad hq hqt))) le_rfl)

/-- The capped exceptional term itself has an expansion with the norm bound
of the polynomial majorant in `l.root.threshold`(i). -/
theorem exists_two_window_exception_expansion {κ s₀ Estar B : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hB : 1 ≤ B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom ι ιχ : Type} {m : MeasurableSpace Ω} [Countable ι] [Countable ιχ]
        {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω},
        outside ≤ m →
      ∀ {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y χ : Ω → ℝ≥0∞}
        (EY : Expansion ι μ outside ce error Y) (Eχ : Expansion ιχ μ outside ce error χ) {dY dχ : ℕ},
        (∀ j, (EY.index j).Admissible dY 0) → (∀ j, (Eχ.index j).Admissible dχ 0) →
      ∀ E t : ℝ, 0 ≤ E → E ≤ Estar → 0 < t → (h : ℝ) ^ (-B) ≤ t →
        ∃ F : Expansion (ιχ × Expansion.PowerIndex ι (N - 1)) μ outside ce error
            ({ω | ENNReal.ofReal t < Y ω}.indicator (fun ω ↦ ENNReal.ofReal (Real.exp (E * h)) * χ ω)),
          (∀ j, (F.index j).Admissible (N * dY + dχ) 0) ∧
          ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
            Eχ.norm CX rad (2 * q) ≤ ENNReal.ofReal B →
            EY.norm CX rad (2 * N * q) ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) →
            F.norm CX rad q ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨γ₀, hγ₀, hγ₀max, HF⟩ := AnomalousScaling.Root.exists_threshold_rare hκ hNs hN4 hB
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro c γ p hc hr h hh Ω Atom ι ιχ m hι hιχ μ hμ outside hout ce error Y χ EY Eχ dY dχ hY hχ E t
    hE hEs ht htB
  obtain ⟨hpoint, F, hF, hFn⟩ := HF c γ p hc hr h hh hout EY Eχ hY hχ E t hE hEs ht
    (Z := fun _ ↦ ENNReal.ofReal (Real.exp (E * h))) fun _ ↦ le_rfl
  let G : Expansion (ιχ × Expansion.PowerIndex ι (N - 1)) μ outside ce error
      ({ω | ENNReal.ofReal t < Y ω}.indicator (fun ω ↦ ENNReal.ofReal (Real.exp (E * h)) * χ ω)) :=
    ⟨F.coeff, F.measurable_coeff, F.index, F.dominates.mono fun ω hω ↦ by
      exact (by simpa only [Set.inter_univ] using hpoint Set.univ ω :
        _ ≤ ENNReal.ofReal (Real.exp (E * h) * (t ^ N)⁻¹) * (χ ω * Y ω ^ N)).trans hω⟩
  exact ⟨G, hF, fun CX rad q hq hqt hb hy ↦ hFn CX rad q hq hqt hb (.inl ⟨hy, htB⟩)⟩

end AnomalousScaling.TwoLevel
