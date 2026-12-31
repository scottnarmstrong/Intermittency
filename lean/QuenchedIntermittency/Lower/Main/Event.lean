module

public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Exponents.Projections.ErrorTail

/-! # The slope-independent event of Theorem 3.1

The full-cube error tail and the bad-volume and depth tails give the
exceptional probability in Step 4 (`05-lower.tex:36`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The matching-cutoff error has the sixth-power budget of Step 4.
The matching-error estimate supplies a quadratic tail, which suffices
for this budget. -/
theorem qilowC_full_cube_tail (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C₄ Γ : ℝ, 2 ≤ C₄ ∧ 0 < Γ ∧ ∀ γ (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ Γ → ∀ (m k : ℤ), 1 ≤ k →
      M.P.toMeasure {ω | C₄ * ((k : ℝ) + 3) ^ 6 <
        1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m)} ≤
        ENNReal.ofReal (C₄ * Real.exp (-(k : ℝ))) := by
  obtain ⟨C, Γ, hC, hΓ, H⟩ := exproj_matching_error_tail d hcstar (θ := 1) le_rfl
  let C₄ := max 2 (C + 1)
  refine ⟨C₄, Γ, le_max_left .., hΓ, ?_⟩
  intro γ M hM hR hγ m k hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 + (k : ℝ)) ^ 2 ≤ ((k : ℝ) + 3) ^ 6 := by
    have hbase : 1 + (k : ℝ) ≤ (k : ℝ) + 3 := by linarith
    refine (pow_le_pow_left₀ (by linarith only [hkr]) hbase 2).trans ?_
    exact pow_le_pow_right₀ (by linarith only [hkr]) (by decide)
  have hp₁ : 1 ≤ ((k : ℝ) + 3) ^ 6 := one_le_pow₀ (by linarith only [hkr])
  have hbudget : 1 + C * (1 + (k : ℝ)) ^ 2 ≤ C₄ * ((k : ℝ) + 3) ^ 6 := by
    calc
      _ ≤ ((k : ℝ) + 3) ^ 6 + C * ((k : ℝ) + 3) ^ 6 :=
        add_le_add hp₁ (mul_le_mul_of_nonneg_left hp hC.le)
      _ = (C + 1) * ((k : ℝ) + 3) ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have htail := H γ M hM hR hγ m 0 k hkr
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    change C₄ * ((k : ℝ) + 3) ^ 6 <
      1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) at hω
    change C * (1 + (k : ℝ)) ^ 2 <
      homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m)
    exact lt_of_add_lt_add_left (hbudget.trans_lt hω)
  · rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _))

/-- The probability of the complement of the Step 4 event, using the
outer-measure bound on the bad-volume event. The set `A` is the almost-sure
regularity event. -/
theorem qilowC_event_of_cell_tests {d : ℕ} [NeZero d] (M : ABKModel d) (m k L : ℤ)
    (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d))
    (Δ : ℕ) (hΔ : 4 ≤ Δ) (hk : 25 * (Δ : ℤ) ≤ k) {Ω₀ U : Set (Vec d)}
    {C₄ Creg : ℝ} (hC₄ : 0 ≤ C₄) (hCreg : 0 ≤ Creg)
    (A : Set (ℤ → ShellField d)) (X : (ℤ → ShellField d) → ℕ)
    (hA : M.P.toMeasure Aᶜ = 0)
    (hX : ∀ j : ℕ, M.P.toMeasure {ω | j ≤ X ω} ≤
      ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) :
    let μ := M.P.toMeasure
    let T := lowT Δ k
    let E := {ω | 1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤
      C₄ * ((k : ℝ) + 3) ^ 6}
    μ Eᶜ ≤ ENNReal.ofReal (C₄ * Real.exp (-(k : ℝ))) →
    let V := lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good)
    μ {ω | (1 / 3) ^ T * volume U < volume (V ω)} ≤ 3 * (1 / 3) ^ T →
    let G := ((E ∩ {ω | (X ω : ℤ) ≤ lowS k}) ∩
      {ω | volume (V ω) ≤ (1 / 3) ^ T * volume U}) ∩ A
    μ Gᶜ ≤ ENNReal.ofReal ((C₄ + Creg * Real.exp (2 * Creg) + 3) * Real.exp (-(lowC0 Δ * k))) := by
  intro μ T E hE V hv G
  have hk₀ : 0 ≤ k := by omega
  have hs : 0 ≤ lowS k := Int.ediv_nonneg hk₀ (by norm_num)
  let j := (lowS k).toNat + 1
  have hj : (j : ℤ) = lowS k + 1 := by simp only [j, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hs]
  have hjset : {ω : ℤ → ShellField d | (X ω : ℤ) ≤ lowS k}ᶜ = {ω | j ≤ X ω} := by
    ext ω
    have hh : j ≤ X ω ↔ (j : ℤ) ≤ X ω := by exact_mod_cast Iff.rfl
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hh, hj]
    omega
  have hc := lowC0_le_quarter (show 1 ≤ Δ by omega)
  have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hck := mul_le_mul_of_nonneg_right hc hkr
  have hjk : (k : ℝ) ≤ 8 * (j : ℝ) := by
    have : k ≤ 8 * (j : ℤ) := by rw [hj, lowS]; omega
    exact_mod_cast this
  let r := Real.exp (-(lowC0 Δ * (k : ℝ)))
  have hr : 0 ≤ r := Real.exp_nonneg _
  have he : Real.exp (-(k : ℝ)) ≤ r := Real.exp_le_exp.2 (by linarith only [hck, hkr])
  have hx : Real.exp (-(2 * (j : ℝ))) ≤ r := Real.exp_le_exp.2 (by linarith only [hck, hjk])
  have ht := three_zpow_neg_lowT_le hΔ hk
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at ht
  have hvr : 3 * (1 / 3 : ℝ≥0∞) ^ T ≤ ENNReal.ofReal (3 * r) := by
    have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3))
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h
  have hGc : Gᶜ = ((Eᶜ ∪ {ω | j ≤ X ω}) ∪ {ω | (1 / 3) ^ T * volume U < volume (V ω)}) ∪ Aᶜ := by
    simp only [G, Set.compl_inter, hjset, Set.compl_ofPred, not_le]
  rw [hGc]
  calc
    _ ≤ ((μ Eᶜ + μ {ω | j ≤ X ω}) + μ {ω | (1 / 3) ^ T * volume U < volume (V ω)}) + μ Aᶜ := by
      exact (measure_union_le _ _).trans (add_le_add_left
        ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _)
    _ ≤ ENNReal.ofReal (C₄ * r) + ENNReal.ofReal (Creg * Real.exp (2 * Creg) * r)
        + ENNReal.ofReal (3 * r) := by
      rw [hA, add_zero]
      exact add_le_add (add_le_add (hE.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hC₄)))
        ((hX j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx (by positivity)))))
        (hv.trans hvr)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The probability of the complement of the Step 4 event, using the
outer-measure bound on the bad-volume event. The set `A` is the almost-sure
regularity event. -/
theorem qilowC_event_of_cells {d : ℕ} [NeZero d] (M : ABKModel d) (e' : Vec d)
    (p cw Cδ K2 ε₂ ε₀ δcnt h CX : ℝ) (b : ℕ) (n m k L : ℤ)
    (Δ : ℕ) (hΔ : 4 ≤ Δ) (hk : 25 * (Δ : ℤ) ≤ k) {Ω₀ U : Set (Vec d)}
    {C₄ Creg : ℝ} (hC₄ : 0 ≤ C₄) (hCreg : 0 ≤ Creg)
    (A : Set (ℤ → ShellField d)) (X : (ℤ → ShellField d) → ℕ)
    (hA : M.P.toMeasure Aᶜ = 0)
    (hX : ∀ j : ℕ, M.P.toMeasure {ω | j ≤ X ω} ≤
      ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) :
    let μ := M.P.toMeasure
    let T := lowT Δ k
    let good (l : ℤ) (z : Fin d → ℤ) :=
      {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z}
    let E := {ω | 1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤
      C₄ * ((k : ℝ) + 3) ^ 6}
    μ Eᶜ ≤ ENNReal.ofReal (C₄ * Real.exp (-(k : ℝ))) →
    let V := lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good)
    μ {ω | (1 / 3) ^ T * volume U < volume (V ω)} ≤ 3 * (1 / 3) ^ T →
    let G := ((E ∩ {ω | (X ω : ℤ) ≤ lowS k}) ∩
      {ω | volume (V ω) ≤ (1 / 3) ^ T * volume U}) ∩ A
    μ Gᶜ ≤ ENNReal.ofReal ((C₄ + Creg * Real.exp (2 * Creg) + 3) * Real.exp (-(lowC0 Δ * k))) :=
  qilowC_event_of_cell_tests M m k L
    (fun l z ↦ {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z})
    Δ hΔ hk hC₄ hCreg A X hA hX

end QuenchedIntermittency
