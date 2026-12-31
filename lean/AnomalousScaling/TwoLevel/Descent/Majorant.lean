module

public import AnomalousScaling.TwoLevel.WindowAB.Majorant

/-!
# Expansions of the two majorants of the descent

The variables `Y^♭ = a (1+S)^6 (1+T)` and `Y^♯ = a (∑ w_k ε_k + T)` of AZ (`09:355`), where
`S = ∑ ε_k` and `T` is the exceptional term `e^{Eh} 1{S > t}` (`l.root.threshold`(i)).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

open AnomalousScaling.Root.Algebra

/-- The exceptional term `cap · 1{τ < ∑ α ε_k}`. -/
@[expose] noncomputable def descentTail {Ω K : Type*} (I : Finset K) (ε : K → Ω → ℝ≥0∞)
    (α τ cap : ℝ≥0∞) : Ω → ℝ≥0∞ :=
  {ω | τ < ∑ k ∈ I, α * ε k ω}.indicator fun _ ↦ cap

/-- Expansions of `a (1+S)^6 (1+T)` and `a (∑ w_k ε_k + T)` from cubic expansions of the errors,
with the norms bounded at the orders `[1, q₀]`. -/
theorem exists_descent_expansions {κ s₀ Estar B : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hN : 1 ≤ N) (hB : 1 ≤ B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom K : Type} {m : MeasurableSpace Ω} {μ : @Measure Ω m}
        [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω}, outside ≤ m →
      ∀ {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} (I : Finset K) (ε : K → Ω → ℝ≥0∞)
        (CX : ℝ) (rad : ℕ → ℝ≥0∞) (q₀ b : ℝ≥0∞), q₀ ≠ ⊤ →
        (∀ k ∈ I, ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ E : Expansion ι μ outside ce error (ε k),
            (∀ j, (E.index j).Admissible 3 0) ∧
            ∀ r ∈ Set.Icc 1 (max 12 (4 * (N : ℝ≥0∞)) * q₀), E.norm CX rad r ≤ b) →
        (I.card : ℝ≥0∞) * b ≤ 1 →
        ∀ E t : ℝ, 0 ≤ E → E ≤ Estar → 0 < t → (h : ℝ) ^ (-B) ≤ t →
        ∀ α : ℝ≥0∞, ((I.card : ℝ≥0∞) * α) * b ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) →
        ∀ (a : ℝ≥0∞) (w : K → ℝ≥0∞),
        let T := descentTail I ε α (ENNReal.ofReal t) (ENNReal.ofReal (Real.exp (E * h)))
        (∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ F : Expansion ι μ outside ce error
              (fun ω ↦ a * ((1 + ∑ k ∈ I, ε k ω) ^ 6 * (1 + T ω))),
            (∀ j, (F.index j).Admissible (18 + 3 * N) 0) ∧
            ∀ q ∈ Set.Icc 1 q₀, F.norm CX rad q ≤ a * 128) ∧
        (∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ F : Expansion ι μ outside ce error (fun ω ↦ a * (∑ k ∈ I, w k * ε k ω + T ω)),
            (∀ j, (F.index j).Admissible (18 + 3 * N) 0) ∧
            ∀ q ∈ Set.Icc 1 q₀,
              F.norm CX rad q ≤ a * ((∑ k ∈ I, w k) * b + ENNReal.ofReal (γ ^ 10))) := by
  obtain ⟨γ₀, hγ₀, hγ₀max, HF⟩ := exists_two_window_exception_expansion hκ hNs hN4 hB
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro c γ p hc hr h hh Ω Atom K m μ hμ outside hout ce error I ε CX rad q₀ b hq₀ hε hsmall
    E t hE hEs ht htB α hα a w T
  classical
  set R : ℝ≥0∞ := max 12 (4 * (N : ℝ≥0∞)) * q₀ with hR
  let bound := fun (_ : K) (r : ℝ≥0∞) ↦ if r ∈ Set.Icc 1 R then b else ⊤
  have Hε (k) (hk : k ∈ I) : ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
      ∃ Ek : Expansion ι μ outside ce error (ε k),
        (∀ j, (Ek.index j).Admissible 3 0) ∧ ∀ r, Ek.norm CX rad r ≤ bound k r := by
    obtain ⟨ι, hι, Ek, hEk, hEn⟩ := hε k hk
    refine ⟨ι, hι, Ek, hEk, fun r ↦ ?_⟩
    by_cases hr : r ∈ Set.Icc 1 R
    · simpa only [bound, ite_eq_left hr] using hEn r hr
    · simp only [bound, ite_eq_right hr, le_top]
  obtain ⟨ιY, hιY, EY, hY, hYn⟩ :=
    exists_two_window_weighted_sum hout I ε (fun _ ↦ α) CX rad bound Hε
  obtain ⟨ιS, hιS, ES, hS, hSn⟩ :=
    exists_two_window_weighted_sum hout I ε (fun _ ↦ 1) CX rad bound Hε
  obtain ⟨ιw, hιw, Ew, hw, hwn⟩ := exists_two_window_weighted_sum hout I ε w CX rad bound Hε
  let : Countable ιY := hιY
  let : Countable ιS := hιS
  let : Countable ιw := hιw
  let one : Expansion Unit μ outside ce error (fun _ ↦ (1 : ℝ≥0∞)) :=
    Expansion.ofOutside measurable_const
  have hone (D : ℕ) (j : Unit) : (one.index j).Admissible D 0 := by
    simp [one, Expansion.ofOutside, PureIndex.Admissible]
  have honen (q : ℝ≥0∞) (hq : 1 ≤ q) : one.norm CX rad q = 1 := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    rw [Expansion.norm_ofOutside, eLpNorm_const 1 hq0 (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]
  obtain ⟨ET0, hT0, hTn0⟩ := HF c γ p hc hr h hh hout EY one hY (hone 0) E t hE hEs ht htB
  let ET : Expansion _ μ outside ce error T := ⟨ET0.coeff, ET0.measurable_coeff, ET0.index, by
    refine ET0.dominates.mono fun ω hω ↦ le_of_eq_of_le ?_ hω
    simp only [T, descentTail, mul_one]⟩
  have hT (j) : (ET.index j).Admissible (18 + 3 * N) 0 :=
    ⟨(hT0 j).1.trans (by omega), (hT0 j).2⟩
  have h12 : (12 : ℝ≥0∞) ≤ max 12 (4 * (N : ℝ≥0∞)) := le_max_left _ _
  have h4N : 4 * (N : ℝ≥0∞) ≤ max 12 (4 * (N : ℝ≥0∞)) := le_max_right _ _
  have h1N : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have hmem (u q : ℝ≥0∞) (hu : 1 ≤ u) (huR : u ≤ max 12 (4 * (N : ℝ≥0∞)))
      (hq : q ∈ Set.Icc 1 q₀) : u * q ∈ Set.Icc 1 R :=
    ⟨one_le_mul hu hq.1, mul_le_mul' huR hq.2⟩
  have hTn (u q : ℝ≥0∞) (hu : 1 ≤ u) (hu2 : u ≤ 2) (hq : q ∈ Set.Icc 1 q₀) :
      ET.norm CX rad (u * q) ≤ ENNReal.ofReal (γ ^ 10) := by
    have hqt := ne_top_of_le_ne_top hq₀ hq.2
    have hut : u ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hu2
    have huq : 1 ≤ u * q := one_le_mul hu hq.1
    have h1 : one.norm CX rad (2 * (u * q)) ≤ ENNReal.ofReal B := by
      rw [honen _ (one_le_mul (by norm_num) huq)]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hB
    have h2 : 2 * (N : ℝ≥0∞) * (u * q) ∈ Set.Icc 1 R := by
      refine ⟨one_le_mul (one_le_mul (by norm_num) h1N) huq, ?_⟩
      rw [← mul_assoc]
      refine mul_le_mul' (le_trans ?_ h4N) hq.2
      refine (mul_le_mul' le_rfl hu2).trans_eq ?_
      ring
    have h3 : EY.norm CX rad (2 * N * (u * q)) ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) := by
      refine (hYn _).trans ?_
      simp only [bound, ite_eq_left h2, Finset.sum_const, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm.le.trans hα
    exact hTn0 CX rad (u * q) huq (ENNReal.mul_ne_top hut hqt) h1 h3
  have hγ10 : ENNReal.ofReal (γ ^ 10) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (pow_le_one₀ hr.1.le (hr.2.1.trans (hγ₀max.trans ?_)))
    norm_num
  constructor
  · let U := (one.add ES).power 5
    let W := one.add ET
    let P := U.mul W le_rfl le_rfl
    let G := P.mulOutside (Z := fun _ ↦ a) measurable_const
    let F : Expansion _ μ outside ce error
        (fun ω ↦ a * ((1 + ∑ k ∈ I, ε k ω) ^ 6 * (1 + T ω))) :=
      ⟨G.coeff, G.measurable_coeff, G.index, by
        refine G.dominates.mono fun ω hω ↦ le_of_eq_of_le ?_ hω
        simp only [one_mul]⟩
    have hU := (one.add ES).admissible_power (D := 3) (aStar := 0)
      (one.admissible_add ES (hone 3) hS) 5
    have hW : ∀ j, (W.index j).Admissible (3 * N) 0 :=
      one.admissible_add ET (hone _) fun j ↦ ⟨(hT0 j).1.trans (by omega), (hT0 j).2⟩
    refine ⟨_, inferInstance, F, fun j ↦ ?_, fun q hq ↦ ?_⟩
    · have hu := hU j.1
      have hv := hW j.2
      exact U.admissible_mul W le_rfl le_rfl (add_le_add hu.1 hv.1) (add_le_add hu.2.1 hv.2.1)
        hu.2.2 hv.2.2
    · have hqt := ne_top_of_le_ne_top hq₀ hq.2
      have h2q : 1 ≤ 2 * q := one_le_mul (by norm_num) hq.1
      have h2qt : 2 * q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hqt
      have hUn : U.norm CX rad (2 * q) ≤ 2 ^ 6 := by
        refine ((one.add ES).norm_power_le hout CX rad h2q h2qt 5).trans
          (pow_le_pow_left' ?_ 6)
        have h6 : ((5 : ℕ) + 1 : ℝ≥0∞) * (2 * q) = 12 * q := by
          rw [← mul_assoc]
          norm_num
        have h12q := hmem 12 q (by norm_num) h12 hq
        rw [h6, one.norm_add, honen _ h12q.1, ← one_add_one_eq_two]
        refine add_le_add le_rfl ((hSn _).trans (le_trans ?_ hsmall))
        simp only [bound, ite_eq_left h12q, one_mul, Finset.sum_const, nsmul_eq_mul, le_refl]
      have hWn : W.norm CX rad (2 * q) ≤ 2 := by
        rw [one.norm_add, honen _ h2q]
        exact (add_le_add le_rfl ((hTn 2 q (by norm_num) le_rfl hq).trans hγ10)).trans_eq
          one_add_one_eq_two
      change G.norm CX rad q ≤ _
      refine (P.norm_mulOutside_const_le hout a CX rad q).trans (mul_le_mul' le_rfl ?_)
      refine (U.norm_mul_le W le_rfl le_rfl hout CX rad hq.1 hqt).trans
        ((mul_le_mul' hUn hWn).trans_eq (by norm_num))
  · let P := Ew.add ET
    let G := P.mulOutside (Z := fun _ ↦ a) measurable_const
    refine ⟨_, inferInstance, G, ?_, fun q hq ↦ ?_⟩
    · exact Ew.admissible_add ET (fun j ↦ ⟨(hw j).1.trans (by omega), (hw j).2⟩) hT
    · have h1q : q ∈ Set.Icc 1 R := by
        have h := hmem 1 q le_rfl (le_trans (by norm_num) h12) hq
        rwa [one_mul] at h
      refine (P.norm_mulOutside_const_le hout a CX rad q).trans (mul_le_mul' le_rfl ?_)
      rw [Ew.norm_add]
      refine add_le_add ((hwn q).trans_eq ?_) ?_
      · simp only [bound, ite_eq_left h1q, Finset.sum_mul]
      · have h := hTn 1 q le_rfl (by norm_num) hq
        rwa [one_mul] at h

end AnomalousScaling.TwoLevel
