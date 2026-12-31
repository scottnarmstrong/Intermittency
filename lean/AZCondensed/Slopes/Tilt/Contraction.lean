module

public import AZCondensed.Slopes.Tilt.Envelope
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.threeScaleLadder
import Mathlib.Tactic.Linarith

/-! # Closing the finite maximum of the lower-pair moments. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

/-- The normalized pair moment in the maximum of the proof of Proposition 8.3. -/
@[expose] def tiltPairMoment (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) (p γ : ℝ)
    (m L : ℤ) (z : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (latticeAverage z n (L - 2) fun y ↦
    (vecNorm (observationVector M n e' obs z L y ω) +
      vecNorm (pairObservationRemainder M n e' obs 0 z m L y ω) / (p * Real.sqrt γ)) ^ p)
    ∂M.P.toMeasure

/-- The maximum D_max over all lower consecutive pairs and inner cell centres,
written as the supremum of the paper's finite family of nonnegative moments. -/
@[expose] def tiltPairMaximum (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) (p γ : ℝ) (g₀ : ℤ) (J k : ℕ) : ℝ≥0∞ :=
  let h := blockLength γ
  let scales := threeScaleLadder n g₀ h J k
  sSup {v | ∃ (i : ℕ) (M' L : ℤ),
    scales[i]? = some M' ∧ scales[i + 1]? = some L ∧ M' < ladderScale g₀ h k ∧
    ∃ zi ∈ cellIndex d (L - 2) (M' - 2),
      v = tiltPairMoment M n e' obs p γ M' L ((3 : ℝ) ^ (L - 2) • fun j ↦ (zi j : ℝ))}

/-- Equation (8.25). The finite lower-pair maximum closes using the terminal and nonterminal pair
moment estimates of the proof of Proposition 8.3. -/
theorem tilt_pair_max_contraction_of_inputs (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (p γ : ℝ) (g₀ : ℤ) (J k : ℕ),
    let h := blockLength γ
    let scales := threeScaleLadder n g₀ h J k
    let m := ladderScale g₀ h k
    let L' := m - ((J : ℤ) + 1) * h
    let S := observationMoment M n e' obs p L' 0
    let D := tiltPairMaximum M n e' obs p γ g₀ J k
    D < ⊤ →
    (∀ i : ℕ, ∀ U L : ℤ, scales[i]? = some U → scales[i + 1]? = some L →
      U < m → L = n + 2 → ∀ zi ∈ cellIndex d (L - 2) (U - 2),
      tiltPairMoment M n e' obs p γ U L ((3 : ℝ) ^ (L - 2) • fun j ↦ (zi j : ℝ)) ≤
        ENNReal.ofReal C * S) →
    (∀ i : ℕ, ∀ U L : ℤ, scales[i]? = some U → scales[i + 1]? = some L →
      U < m → L ≠ n + 2 → ∀ zi ∈ cellIndex d (L - 2) (U - 2),
      tiltPairMoment M n e' obs p γ U L ((3 : ℝ) ^ (L - 2) • fun j ↦ (zi j : ℝ)) ≤
        ENNReal.ofReal C * S + D / 2) →
    D ≤ ENNReal.ofReal C * S + D / 2 ∧ D ≤ ENNReal.ofReal C' * S := by
  refine ⟨2 * C, by positivity, ?_⟩
  intro M n e' obs p γ g₀ J k h scales m L' S D hfin hlast hother
  have hD : D ≤ ENNReal.ofReal C * S + D / 2 := by
    change sSup _ ≤ _
    apply sSup_le
    rintro v ⟨i, U, L, hU, hL, hm, zi, hzi, rfl⟩
    by_cases hterminal : L = n + 2
    · exact (hlast i U L hU hL hm hterminal zi hzi).trans le_self_add
    · exact hother i U L hU hL hm hterminal zi hzi
  refine ⟨hD, ?_⟩
  let B := ENNReal.ofReal C * S
  have htwo : ENNReal.ofReal (2 * C) * S = 2 * B := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    norm_num [B]
  rw [htwo]
  by_cases hB : B = ⊤
  · rw [hB, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    exact le_top
  have hDhalf : D / 2 ≠ ∞ :=
    ne_of_lt (((ENNReal.div_le_iff (by norm_num) (by simp)).2
      (by simpa only [mul_one] using mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 2 by norm_num) D)).trans_lt hfin)
  have hsum : B + D / 2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hB, hDhalf⟩
  have hreal := (ENNReal.toReal_le_toReal hfin.ne hsum).2 hD
  rw [ENNReal.toReal_add hB hDhalf, ENNReal.toReal_div] at hreal
  have h2B : 2 * B ≠ ∞ := ENNReal.mul_ne_top (by simp) hB
  apply (ENNReal.toReal_le_toReal hfin.ne h2B).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  norm_num at hreal
  linarith

end

end AZCondensed.Slopes
