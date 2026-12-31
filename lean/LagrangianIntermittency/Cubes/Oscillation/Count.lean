module

public import IntermittentField.Frozen.Defs.cubeError
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import LagrangianIntermittency.Cubes.Oscillation.Terms
import IntermittentField.Frozen.card_badScales_tail
import IntermittentField.Dissipation.Moments.Osc.Weights

/-! # The weights of the backward chain (Proposition 4.3, Step 1, `e.cubes.weights`)

The exponential moment of the excess of the number of bad scales over its linear allowance. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

open IntermittentField

/-- For orders `v ≤ c₂/γ`, the excess `max 0 (N - δ #I)` of the number `N` of the scales `l ∈ [j, i']`
with `ε < ℰ_l` has an exponential moment of order `vβ` at most `3`. -/
theorem liosc_count_exp (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ c₂ γw : ℝ, 0 < c₂ ∧ 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (x : Vec d) (j i : ℤ), j ≤ i → i ≤ m → ∀ v : ℝ, 0 ≤ v → v ≤ c₂ / γ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (v * β * max 0
        ((((Finset.Icc j i).filter fun l ↦ ε < cubeError M m x l (1 / 32) ω).card : ℝ) -
          δ * ((i : ℝ) - j + 1)))) ∂M.P.toMeasure ≤ 3 := by
  obtain ⟨Cε, γε, hCε, hγε, hcount⟩ := card_badScales_tail d hd cstar hcstar ε hε hε1
  have hCpos : 0 < Cε := by linarith
  refine ⟨1 / (2 * β * Cε), min γε (δ / Cε), by positivity, lt_min hγε (div_pos hδ hCpos), ?_⟩
  intro γ hγ hγw M hM hRot m x j i hji him v hv hvc
  have hsmall : Cε * γ ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hCpos).mp (hγw.trans (min_le_right _ _))
  have hlen : 0 ≤ (i : ℝ) - j + 1 := by
    have : (j : ℝ) ≤ i := by exact_mod_cast hji
    linarith
  refine osc_excess_exp_le (osc_measurable_badCount M x m j i him ε) (a := v * β)
    (b := (Cε * γ)⁻¹) (by positivity) (by positivity) ?_ ?_ (mul_nonneg hδ.le hlen)
  · rw [← one_div, le_div_iff₀ (by positivity : 0 < Cε * γ)]
    have := (le_div_iff₀ hγ).mp hvc
    calc 2 * (v * β) * (Cε * γ) = 2 * β * Cε * (v * γ) := by ring
      _ ≤ 2 * β * Cε * (1 / (2 * β * Cε)) := by gcongr
      _ = 1 := by field_simp
  · intro t ht
    have hcrit : Cε * γ * ((i : ℝ) - j + 1) ≤ t :=
      (mul_le_mul_of_nonneg_right hsmall hlen).trans ht
    simpa only [div_eq_mul_inv] using
      hcount γ hγ (hγw.trans (min_le_left _ _)) M hM hRot m x j i hji him t hcrit

/-- The `p`-th moment of `liosc_A` is at most `3` for orders `p ≤ c₂/γ` (`e.cubes.weights`). -/
theorem liosc_A_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (Hb : ℕ) :
    ∃ c₂ γw : ℝ, 0 < c₂ ∧ 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m J j i : ℤ, j ≤ i → j ≤ J → J + Hb ≤ m → ∀ y : Fin d → ℤ, ∀ p : ℝ, 0 ≤ p → p ≤ c₂ / γ →
      ∫⁻ ω, ENNReal.ofReal (liosc_A M ε β δ Hb n m J j i y ω ^ p) ∂M.P.toMeasure ≤ 3 := by
  obtain ⟨c₂, γw, hc₂, hγw, hcount⟩ := liosc_count_exp d hd cstar hcstar hε hε1 hβ hδ
  refine ⟨c₂, γw, hc₂, hγw, fun γ hγ hγw' M hM hRot n m J j i hji hjJ hJm y p hp hpc ↦ ?_⟩
  have h1 : j ≤ min i J + Hb := (le_min hji hjJ).trans (by omega)
  have h2 : min i J + Hb ≤ m := by omega
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) (hcount γ hγ hγw' M hM hRot m
    (latticePt n y) j (min i J + Hb) h1 h2 p hp hpc)
  unfold liosc_A
  rw [← Real.exp_mul]
  congr 2
  push_cast
  ring_nf

end LagrangianIntermittency
