module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidSolution
public import ScalarMultifractal.Increments.Variation
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Frozen.inviscidSolution_eq
import IntermittentField.Inviscid.Limit.Solution

/-! # Measurability of the increments at `ν = 0` (Theorem 3.14)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, where the measurability of the averages is implicit. The solutions
at `ν = 0` have a version which is jointly measurable in the environment, the slope and the point. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Increments
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

/-- **Measurability of the averages of the increments over a set.** -/
theorem exists_aemeasurable_pairMean (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ : Vec d) (p : ℝ) (Q : Set (Vec d)),
        AEMeasurable (fun ω ↦ pairMean (inviscidSolution 0 ξ ω) p Q) M.P.toMeasure := by
  obtain ⟨γ₀, hγ₀, H⟩ := ivlim_ae_inviscidSolution d hd cstar hc.1
  refine ⟨γ₀, hγ₀, fun γ M hγ hle hM hR ξ p Q ↦ ?_⟩
  obtain ⟨α, -, H⟩ := H γ hγ hle
  obtain ⟨h1, h2⟩ := H M hM hR
  obtain ⟨U, hU, hUe, -⟩ := inc_exists_measurable_solution (P := M.P.toMeasure) (m := 0)
    (h1.mono fun ω h e ↦ ⟨_, (h 0 e).1, fun v hv ↦ (inviscidSolution_eq hv).symm⟩)
    (h2.mono fun ω h a b e e' ↦ h 0 a b e e')
  have hUξ : Measurable fun z : ((ℤ → ShellField d) × Vec d) × Vec d ↦ ENNReal.ofReal |U z.1.1 ξ z.1.2 - U z.1.1 ξ z.2| ^ p :=
    ((hU.comp (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd))).sub
      (hU.comp (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_snd)))).abs.ennreal_ofReal.pow_const p
  refine ⟨fun ω ↦ pairMean (U ω ξ) p Q, ?_, ?_⟩
  · unfold pairMean
    exact (((hUξ.lintegral_prod_right' (ν := volume.restrict Q)).lintegral_prod_right'
      (ν := volume.restrict Q)).const_mul _).const_mul _
  · filter_upwards [hUe] with ω hω
    simp only [hω]

end ScalarMultifractal.Thin.Rates
