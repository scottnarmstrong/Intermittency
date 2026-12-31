module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Passing to the limit in a conditional expectation

`sections/07-pf-composition.tex:28`: if `F_t → F` and `G_t → G` in `L¹(P)` and `E[F_t | 𝒢] = G_t`,
then `E[F | 𝒢] = G`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}

/-- The `L¹` limit of conditional expectations. -/
theorem condExp_ae_eq_of_tendsto_eLpNorm_one {𝒢 : MeasurableSpace Ω} [IsFiniteMeasure P]
    {l : Filter ι} [l.NeBot] {F : Ω → ℝ} {Ft Gt : ι → Ω → ℝ} {G : Ω → ℝ}
    (hF : Integrable F P) (hFt : ∀ᶠ t in l, Integrable (Ft t) P)
    (hc : ∀ᶠ t in l, P[Ft t | 𝒢] =ᵐ[P] Gt t)
    (h1 : Tendsto (fun t => eLpNorm (Ft t - F) 1 P) l (𝓝 0))
    (h2 : Tendsto (fun t => eLpNorm (Gt t - G) 1 P) l (𝓝 0)) :
    P[F | 𝒢] =ᵐ[P] G := by
  have hbd : ∀ᶠ t in l, eLpNorm (P[F | 𝒢] - G) 1 P ≤ eLpNorm (Ft t - F) 1 P + eLpNorm (Gt t - G) 1 P := by
    filter_upwards [hFt, hc] with t hFt hc
    have e1 : P[F | 𝒢] - G = (P[F | 𝒢] - P[Ft t | 𝒢]) + (P[Ft t | 𝒢] - G) := by ring
    have e2 : P[F | 𝒢] - P[Ft t | 𝒢] =ᵐ[P] P[F - Ft t | 𝒢] := (condExp_sub hF hFt 𝒢).symm
    have e3 : P[Ft t | 𝒢] - G =ᵐ[P] Gt t - G := hc.sub (Filter.EventuallyEq.refl _ _)
    calc eLpNorm (P[F | 𝒢] - G) 1 P
        = eLpNorm ((P[F | 𝒢] - P[Ft t | 𝒢]) + (P[Ft t | 𝒢] - G)) 1 P := by rw [← e1]
      _ ≤ eLpNorm (P[F | 𝒢] - P[Ft t | 𝒢]) 1 P + eLpNorm (P[Ft t | 𝒢] - G) 1 P :=
          eLpNorm_add_le le_rfl
      _ ≤ eLpNorm (F - Ft t) 1 P + eLpNorm (Gt t - G) 1 P := by
          rw [eLpNorm_congr_ae e2, eLpNorm_congr_ae e3]
          exact add_le_add (eLpNorm_condExp_le_eLpNorm _ le_rfl) le_rfl
      _ = _ := by rw [← eLpNorm_neg (Ft t - F) 1 P, neg_sub]
  have hlim := h1.add h2
  rw [add_zero] at hlim
  have h0 : eLpNorm (P[F | 𝒢] - G) 1 P ≤ 0 := ge_of_tendsto hlim hbd
  have : P[F | 𝒢] - G =ᵐ[P] 0 := by
    rw [← eLpNorm_eq_zero_iff one_ne_zero]
    exact le_antisymm h0 bot_le
  filter_upwards [this] with ω hω
  simpa [sub_eq_zero] using hω

end MatrixChaos
