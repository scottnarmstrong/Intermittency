module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Dissipation.Log
import IntermittentField.Exponents.Second.Pass2.Two
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Frozen.inviscidStructureFn_two

/-! Proof of `IntermittentField.dissipationMoment_exponent` (Theorem 3.4(d), (e.B.dissipation),
(e.B.mu)): `extwo_two` (e.ex.two) gives the logarithmic bound; the limits come from
`exists_inviscidExponent` and `inviscidStructureFn_two`, all theorems. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem dissipationMoment_exponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ (N : ℤ) (hN : 2 ≤ N),
          0 < dissipationMoment M μ q N hN ∧ dissipationMoment M μ q N hN < ⊤ ∧
          |Real.log (dissipationMoment M μ q N hN).toReal -
              Real.log (inviscidStructureFn M e' (2 * q) N hN).toReal + γ * q * N * Real.log 3| ≤
            Cpγ (2 * q) * Real.log (N + 2)) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃ μq : ℝ,
          Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 μq) ∧
          Tendsto (fun k : ℕ ↦
            Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
              ((k : ℝ) + 2)) atTop (𝓝 (μq + γ * q)) ∧
          |μq - 2 * γ * q * (q - 1) / (d + 2)| ≤ C / h * γ * growthExponent d (2 * q)) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ 1 (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, crg1, C1, hγ1, hcrg1, hC1, H1⟩ :=
    IntermittentField.exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨crg0, hcrg0, H2⟩ := extwo_two d hd cstar hcstar κ hκ
  obtain ⟨γ3, hγ3, H3⟩ := IntermittentField.inviscidStructureFn_two d hd cstar hcstar
  obtain ⟨γ2, hγ2, H2'⟩ := H2 (min crg1 crg0) (lt_min hcrg1 hcrg0) (min_le_right _ _)
  refine ⟨min (min γ1 γ2) γ3, min crg1 crg0, C1, lt_min (lt_min hγ1 hγ2) hγ3,
    lt_min hcrg1 hcrg0, hC1, fun γ hγ hγle ↦ ?_⟩
  intro h pstar
  have hγ1' : γ ≤ γ1 := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2' : γ ≤ γ2 := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ3' : γ ≤ γ3 := hγle.trans (min_le_right _ _)
  obtain ⟨cγ, Cγ, -, -, H3γ⟩ := H3 γ hγ hγ3'
  obtain ⟨hp4, Hq⟩ := H2' γ hγ hγ2'
  obtain ⟨-, Cp1, H1γ⟩ := H1 γ hγ hγ1'
  have hh0 : (0 : ℝ) ≤ h := by
    have hk : (0 : ℝ) ≤ κ := by linarith [hκ.1]
    exact Int.cast_nonneg (Int.ceil_nonneg (mul_nonneg hk (abs_nonneg (Real.logb 3 γ))))
  have hpl : pstar ≤ crg1 * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    have hx : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (mul_nonneg hγ.le hh0) _
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx
  -- the logarithmic bound with a constant depending on `q` only
  have HK : ∀ q : ℝ, ∃ K : ℝ, 1 ≤ q → q ≤ pstar / 2 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        0 < dissipationMoment M μ q N hN ∧ dissipationMoment M μ q N hN < ⊤ ∧
        |Real.log (dissipationMoment M μ q N hN).toReal -
            Real.log (inviscidStructureFn M e' (2 * q) N hN).toReal + γ * q * N * Real.log 3| ≤
          K * Real.log (N + 2) := by
    intro q
    by_cases hq : 1 ≤ q ∧ q ≤ pstar / 2
    · obtain ⟨c, C, hc, hC, HH⟩ := Hq q hq.1 hq.2
      refine ⟨|Real.log c| + |Real.log C| + 48 * q, fun _ _ M hM hrot μ hμ e' he N hN ↦ ?_⟩
      obtain ⟨h0, ht, hl, hu⟩ := HH M hM hrot μ hμ e' he N hN
      exact ⟨h0, ht, exdiss_log_bound c C q γ hc hC (by linarith [hq.1]) N hN _ _ h0 ht hl hu⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hq⟩
  choose Kq hK using HK
  refine ⟨hp4, fun p ↦ Kq (p / 2), fun M hM hrot μ hμ e' he ↦ ?_⟩
  obtain ⟨ξ, hξ, -, -, hbd, -⟩ := H1γ M hM hrot
  have hc2 : ∀ q : ℝ, 2 * q / 2 = q := fun q ↦ by ring
  have hD : ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 →
      Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 (ξ (2 * q) - γ * q)) := fun q hq1 hq2 ↦ by
    refine exdiss_tendsto (K := Kq q) (fun k ↦ ?_)
      ((hξ e' he (2 * q) (by linarith) (by linarith)).1)
    obtain ⟨-, -, hb⟩ := hK q hq1 hq2 M hM hrot μ hμ e' he ((k : ℤ) + 2) (by omega)
    have e1 : (((k : ℤ) + 2 : ℤ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have e2 : (k : ℝ) + 2 + 2 = (k : ℝ) + 4 := by ring
    rw [e1, e2] at hb
    exact hb
  refine ⟨fun q hq1 hq2 N hN ↦ ?_, fun q hq1 hq2 ↦ ?_, ?_⟩
  · obtain ⟨h0, ht, hb⟩ := hK q hq1 hq2 M hM hrot μ hμ e' he N hN
    refine ⟨h0, ht, ?_⟩
    beta_reduce
    rw [hc2]
    exact hb
  · refine ⟨ξ (2 * q) - γ * q, hD q hq1 hq2, ?_, ?_⟩
    · simpa using (hξ e' he (2 * q) (by linarith) (by linarith)).1
    · obtain ⟨h1, h2⟩ := hbd (2 * q) (by linarith) (by linarith)
      have h3 := le_trans (le_max_right _ _) h1
      have hA : growthExponent d (2 * q) - q = 2 * q * (q - 1) / (d + 2) := by
        unfold growthExponent
        have : (0 : ℝ) < (d : ℝ) + 2 := by positivity
        field_simp
        ring
      have hA' : 2 * γ * q * (q - 1) / (d + 2) = γ * (growthExponent d (2 * q) - q) := by
        rw [hA]; ring
      rw [hA', abs_le]
      constructor <;> nlinarith
  · have hq : (1 : ℝ) ≤ pstar / 2 := by linarith
    have h1 := hD 1 le_rfl hq
    have h2 := (hξ e' he (2 * 1) (by norm_num) (by linarith)).1
    rw [mul_one] at h1 h2
    have h3 := tendsto_nhds_unique h2 (H3γ M hM hrot e' he).2
    rw [h3] at h1
    simpa using h1

end

end IntermittentField.Provider
