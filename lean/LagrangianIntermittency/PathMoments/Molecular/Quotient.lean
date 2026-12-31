module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The quotient in `e.A.time` (`sections/09-path.tex:160`)

If `L_N = −a Δ_N δ + O(X Δ_N δ + B)` and `D_N = −(2 − γ) Δ_N δ + O(K)` with `Δ_N → ∞`, `γ ≤ 1`, then
eventually `∣L_N / D_N − a/(2 − γ)∣ ≤ X + ε`, since `2 − γ ≥ 1`. -/

public section

open Filter

namespace LagrangianIntermittency.PathMoments

theorem ljmol_quotient_limit {L D Δ : ℕ → ℝ} {a γ X B K δ : ℝ} (hδ : 0 < δ) (hγ : γ ≤ 1)
    (hX : 0 ≤ X) (hB : 0 ≤ B) (hK : 0 ≤ K) (hΔ : Tendsto Δ atTop atTop)
    (hL : ∀ N, |L N + a * (Δ N * δ)| ≤ X * (Δ N * δ) + B)
    (hD : ∀ N, |D N + (2 - γ) * (Δ N * δ)| ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |L N / D N - a / (2 - γ)| ≤ X + ε := by
  set ϑ := a / (2 - γ) with hϑ
  have h2 : 0 < 2 - γ := by linarith
  have hϑ2 : ϑ * (2 - γ) = a := by rw [hϑ]; field_simp
  set B' := B + |ϑ| * K + (X + ε) * K with hB'
  have hev : ∀ᶠ N in atTop, (B' / ε + K + 1) / δ ≤ Δ N := hΔ.eventually_ge_atTop _
  filter_upwards [hev] with N hN
  set u := Δ N * δ with hu
  have hu1 : B' / ε + K + 1 ≤ u := (div_le_iff₀ hδ).1 hN
  have hB'0 : 0 ≤ B' := by positivity
  have hK1 : K + 1 ≤ u := by have : 0 ≤ B' / ε := by positivity
                             linarith
  have hεu : B' ≤ ε * u := by
    have := (div_le_iff₀ hε).1 (show B' / ε ≤ u by linarith [(show 0 ≤ K from hK)])
    linarith
  have hu0 : 0 < u := by linarith
  -- numerator
  have hnum : |L N - ϑ * D N| ≤ X * u + (B + |ϑ| * K) := by
    have e : L N - ϑ * D N = (L N + a * u) - ϑ * (D N + (2 - γ) * u) := by
      rw [← hϑ2]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := hL N
    have := hD N
    have := mul_le_mul_of_nonneg_left (hD N) (abs_nonneg ϑ)
    linarith
  -- denominator
  have hDu : u - K ≤ |D N| := by
    have h1 := (abs_le.1 (hD N)).2
    have h3 : (2 - γ) * u ≥ u := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hDpos : 0 < |D N| := by linarith
  have hD0 : D N ≠ 0 := abs_pos.1 hDpos
  have : L N / D N - ϑ = (L N - ϑ * D N) / D N := by field_simp
  rw [this, abs_div, div_le_iff₀ hDpos]
  calc |L N - ϑ * D N| ≤ X * u + (B + |ϑ| * K) := hnum
    _ ≤ (X + ε) * (u - K) := by nlinarith
    _ ≤ (X + ε) * |D N| := mul_le_mul_of_nonneg_left hDu (by positivity)

end LagrangianIntermittency.PathMoments
