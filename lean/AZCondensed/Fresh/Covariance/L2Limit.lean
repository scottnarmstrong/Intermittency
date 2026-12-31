module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # L² limits of centred fields -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AZCondensed.Fresh.Covariance

/-- Uniform bounds on the tails of a pointwise almost-sure convergent
sequence give the same bounds on its error from the limit. -/
theorem eventually_uniform_eLpNorm_sub_le_of_ae_tendsto
    {Ω X E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {V : ℕ → X → Ω → E} {W : X → Ω → E} {p : ℝ≥0∞}
    {s : Set X} {r : ℕ → ℝ≥0∞}
    (hV : ∀ n x, x ∈ s → AEStronglyMeasurable (V n x) μ)
    (hW : ∀ x ∈ s, AEStronglyMeasurable (W x) μ)
    (hlim : ∀ x ∈ s, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ V n x ω) atTop (𝓝 (W x ω)))
    (hbound : ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ x ∈ s, eLpNorm (V m x - V n x) p μ ≤ r n) :
    ∀ᶠ n in atTop, ∀ x ∈ s, eLpNorm (W x - V n x) p μ ≤ r n := by
  filter_upwards [hbound] with n hn x hx
  exact Lp.eLpNorm_le_of_ae_tendsto (hn.mono fun _ hm ↦ hm x hx)
    (fun m ↦ (hV m x hx).sub (hV n x hx)) ((hW x hx).sub (hV n x hx))
    ((hlim x hx).mono fun _ h ↦ h.sub tendsto_const_nhds)

/-- Expectations commute with convergence in L² on a probability space. -/
theorem tendsto_integral_of_tendsto_eLpNorm_two_sub
    {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι} {V : ι → Ω → E} {W : Ω → E}
    (hV : ∀ᶠ n in l, MemLp (V n) 2 μ)
    (h₂ : Tendsto (fun n ↦ eLpNorm (V n - W) 2 μ) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, V n ω ∂μ) l (𝓝 (∫ ω, W ω ∂μ)) := by
  apply tendsto_integral_of_L1' W (hV.mono fun _ h ↦ h.integrable (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ ↦ zero_le) (fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le
      (μ := μ) (f := V n - W) (by norm_num))

end AZCondensed.Fresh.Covariance
