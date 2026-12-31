module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # `L²` closeness of bounded continuous functions of `L¹`-close tuples (`06:104`)

If `A N` is bounded in `L¹(ρ N)` and `‖A N - B N‖ → 0` in `L¹(ρ N)`, then `E |g(A N) - g(B N)|² → 0` for every
bounded continuous `g`: `g` is uniformly continuous on compact sets, bounded, and the exceptional events
`{‖A N‖ > R}` and `{‖A N - B N‖ > δ}` are small by Markov. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Θ : Type*} [MeasurableSpace Θ]

theorem gncells_l2_close (ρ : ℕ → Measure Θ) [∀ N, IsProbabilityMeasure (ρ N)] (A B : ℕ → Θ → E)
    (hA : ∀ N, AEMeasurable (fun θ ↦ ‖A N θ‖) (ρ N))
    (hAB : ∀ N, AEMeasurable (fun θ ↦ ‖A N θ - B N θ‖) (ρ N))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal ‖A N θ‖ ∂ρ N ≤ ENNReal.ofReal C)
    (hclose : Tendsto (fun N ↦ ∫⁻ θ, ENNReal.ofReal ‖A N θ - B N θ‖ ∂ρ N) atTop (𝓝 0))
    (g : E →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫⁻ θ, ENNReal.ofReal ((g (A N θ) - g (B N θ)) ^ 2) ∂ρ N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hmom
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨e, he, hle⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    by_cases h : ε = ⊤
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
  set G : ℝ := ‖g‖ with hG
  set C' : ℝ := max C 0 with hC'
  have hG0 : 0 ≤ G := norm_nonneg _
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hgG : ∀ x y, (g x - g y) ^ 2 ≤ 4 * G ^ 2 := fun x y ↦ by
    have h1 := g.norm_coe_le_norm x
    have h2 := g.norm_coe_le_norm y
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    nlinarith
  set ε₁ : ℝ := min 1 (e / 4) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  set R : ℝ := 16 * G ^ 2 * C' / e + 1 with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ 16 * G ^ 2 * C' / e := by positivity
                         linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y : E, ‖x‖ ≤ R → ‖x - y‖ ≤ δ →
      |g x - g y| ≤ ε₁ := by
    have hcomp : IsCompact (Metric.closedBall (0 : E) (R + 1)) := isCompact_closedBall _ _
    have huc := hcomp.uniformContinuousOn_of_continuous g.continuous.continuousOn
    obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuousOn_iff.1 huc ε₁ hε₁0
    refine ⟨min (δ' / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun x y hx hxy ↦ ?_⟩
    have hxy' : ‖x - y‖ ≤ 1 := hxy.trans (min_le_right _ _)
    have hy : ‖y‖ ≤ R + 1 := by
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at hxy'; linarith [norm_sub_norm_le y x]
    have := hu x (by simpa using hx.trans (by linarith)) y (by simpa using hy)
      (by rw [dist_eq_norm]; exact lt_of_le_of_lt (hxy.trans (min_le_left _ _)) (by linarith))
    rw [Real.dist_eq] at this
    exact this.le
  set η : ℝ := e * δ / (16 * G ^ 2 + 16) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hC, (ENNReal.tendsto_nhds_zero.1 hclose) (ENNReal.ofReal η) (by positivity)] with N hN hN'
  refine le_trans ?_ hle
  have hpt : ∀ θ, (g (A N θ) - g (B N θ)) ^ 2 ≤ ε₁ ^ 2 + 4 * G ^ 2 / R * ‖A N θ‖ +
      4 * G ^ 2 / δ * ‖A N θ - B N θ‖ := fun θ ↦ by
    have h1 : 0 ≤ 4 * G ^ 2 / R * ‖A N θ‖ := by positivity
    have h2 : 0 ≤ 4 * G ^ 2 / δ * ‖A N θ - B N θ‖ := by positivity
    by_cases hx : ‖A N θ‖ ≤ R
    · by_cases hy : ‖A N θ - B N θ‖ ≤ δ
      · have := hδ _ _ hx hy
        have := sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
        nlinarith [sq_nonneg ε₁]
      · have : 4 * G ^ 2 ≤ 4 * G ^ 2 / δ * ‖A N θ - B N θ‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
          exact mul_le_mul_of_nonneg_left (not_le.1 hy).le (by positivity)
        linarith [hgG (A N θ) (B N θ), sq_nonneg ε₁]
    · have : 4 * G ^ 2 ≤ 4 * G ^ 2 / R * ‖A N θ‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
        exact mul_le_mul_of_nonneg_left (not_le.1 hx).le (by positivity)
      linarith [hgG (A N θ) (B N θ), sq_nonneg ε₁]
  calc ∫⁻ θ, ENNReal.ofReal ((g (A N θ) - g (B N θ)) ^ 2) ∂ρ N
      ≤ ∫⁻ θ, (ENNReal.ofReal (ε₁ ^ 2) + ENNReal.ofReal (4 * G ^ 2 / R) * ENNReal.ofReal ‖A N θ‖ +
          ENNReal.ofReal (4 * G ^ 2 / δ) * ENNReal.ofReal ‖A N θ - B N θ‖) ∂ρ N := by
        refine lintegral_mono fun θ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt θ)
    _ = ENNReal.ofReal (ε₁ ^ 2) + ENNReal.ofReal (4 * G ^ 2 / R) * ∫⁻ θ, ENNReal.ofReal ‖A N θ‖ ∂ρ N +
          ENNReal.ofReal (4 * G ^ 2 / δ) * ∫⁻ θ, ENNReal.ofReal ‖A N θ - B N θ‖ ∂ρ N := by
        rw [lintegral_add_right' _ ((hAB N).ennreal_ofReal.const_mul _),
          lintegral_add_right' _ ((hA N).ennreal_ofReal.const_mul _), lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp
    _ ≤ ENNReal.ofReal (ε₁ ^ 2) + ENNReal.ofReal (4 * G ^ 2 / R) * ENNReal.ofReal C' +
          ENNReal.ofReal (4 * G ^ 2 / δ) * ENNReal.ofReal η := by
        gcongr
        exact hN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (ε₁ ^ 2 + 4 * G ^ 2 / R * C' + 4 * G ^ 2 / δ * η) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal e := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ε₁ ^ 2 ≤ e / 4 := by
          have : ε₁ ≤ 1 := min_le_left _ _
          nlinarith [min_le_right 1 (e / 4), sq_nonneg ε₁]
        have h2 : 4 * G ^ 2 / R * C' ≤ e / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
          have : e / 4 * R = e / 4 + 4 * G ^ 2 * C' := by rw [hR]; field_simp; ring
          nlinarith
        have h3 : 4 * G ^ 2 / δ * η ≤ e / 4 := by
          have : 4 * G ^ 2 / δ * η = 4 * G ^ 2 * e / (16 * G ^ 2 + 16) := by rw [hη]; field_simp
          rw [this, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg G, he]
        linarith

end IntermittentField
