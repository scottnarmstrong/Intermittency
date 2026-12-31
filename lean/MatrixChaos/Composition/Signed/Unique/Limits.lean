module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Limits in `L²` of a family of random variables

Two `L²` limits of the same family agree almost surely, and the mean passes to an `L²` limit
(`sections/07-pf-composition.tex:12`, "the mean passes to the limit").
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι} [l.NeBot]

/-- Two `L²` limits of the same family agree almost surely. -/
theorem ae_eq_of_tendsto_eLpNorm_two {F : ι → Ω → ℝ} {A A' : Ω → ℝ}
    (h : Tendsto (fun t => eLpNorm (F t - A) 2 P) l (𝓝 0))
    (h' : Tendsto (fun t => eLpNorm (F t - A') 2 P) l (𝓝 0)) : A =ᵐ[P] A' := by
  have hle (t : ι) : eLpNorm (A - A') 2 P ≤ eLpNorm (F t - A') 2 P + eLpNorm (F t - A) 2 P := by
    have := eLpNorm_sub_le (f := F t - A') (g := F t - A) (p := 2) (μ := P) (by norm_num)
    rwa [sub_sub_sub_cancel_left] at this
  have h0 := ge_of_tendsto' (h'.add h) hle
  rw [add_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff (by norm_num)] at h0
  exact h0.mono fun ω hω => sub_eq_zero.1 hω

/-- The mean passes to the `L²` limit of integrable random variables of constant mean. -/
theorem integral_eq_of_tendsto_eLpNorm_two [IsProbabilityMeasure P] {F : ι → Ω → ℝ} {A : Ω → ℝ}
    (hF : ∀ t, Integrable (F t) P) (hA : Integrable A P) {c : ℝ} (hc : ∀ t, ∫ ω, F t ω ∂P = c)
    (h : Tendsto (fun t => eLpNorm (F t - A) 2 P) l (𝓝 0)) : ∫ ω, A ω ∂P = c := by
  have hle (t : ι) : ‖(∫ ω, A ω ∂P) - c‖ₑ ≤ eLpNorm (F t - A) 2 P := by
    have e : (∫ ω, A ω ∂P) - c = ∫ ω, (A ω - F t ω) ∂P := by
      rw [integral_sub hA (hF t), hc t]
    calc ‖(∫ ω, A ω ∂P) - c‖ₑ = ‖∫ ω, (A ω - F t ω) ∂P‖ₑ := by rw [e]
      _ ≤ ∫⁻ ω, ‖A ω - F t ω‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (A - F t) 1 P := (eLpNorm_one_eq_lintegral_enorm (hA.sub (hF t)).1).symm
      _ ≤ eLpNorm (A - F t) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = eLpNorm (F t - A) 2 P := eLpNorm_sub_comm _ _ _ _
  have := ge_of_tendsto' h hle
  rw [nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at this
  exact this

end MatrixChaos
