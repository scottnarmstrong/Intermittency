module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Fatou's lemma for moments of `L²` limits

If `F_n → G` in `L²` and `∫⁻ ‖F_n‖ₑ^q ≤ M` for all `n`, then `∫⁻ ‖G‖ₑ^q ≤ M`: along a subsequence the
convergence is almost sure (`sections/07-pf-composition.tex:3`; the moments of the flow `φ_{s,t}(x)`
from those of its Euler approximations).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]

/-- **Fatou for `q`-th moments of `L²` limits.** -/
theorem lintegral_enorm_pow_le_of_tendsto_eLpNorm {F : ℕ → Ω → E} {G : Ω → E} {q : ℕ} {M : ℝ≥0∞}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hlim : Tendsto (fun n => eLpNorm (F n - G) 2 P) atTop (𝓝 0))
    (hM : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ^ q ∂P ≤ M) : ∫⁻ ω, ‖G ω‖ₑ ^ q ∂P ≤ M := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae
  have hpt : ∀ᵐ ω ∂P, ‖G ω‖ₑ ^ q = liminf (fun k => ‖F (ns k) ω‖ₑ ^ q) atTop := by
    filter_upwards [hae] with ω hω
    exact (((ENNReal.continuous_pow q).tendsto _).comp
      ((continuous_enorm.tendsto _).comp hω)).liminf_eq.symm
  calc ∫⁻ ω, ‖G ω‖ₑ ^ q ∂P = ∫⁻ ω, liminf (fun k => ‖F (ns k) ω‖ₑ ^ q) atTop ∂P :=
        lintegral_congr_ae hpt
    _ ≤ liminf (fun k => ∫⁻ ω, ‖F (ns k) ω‖ₑ ^ q ∂P) atTop :=
        lintegral_liminf_le' fun k => ((hF (ns k)).enorm.pow_const q)
    _ ≤ M := (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (.of_forall fun k => hM _))

end MatrixChaos
