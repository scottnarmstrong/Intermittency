module

public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Signed.NinthProof.Osc
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import IntermittentField.Exponents.Oscillation.Limit.Conv
import IntermittentField.Exponents.Oscillation.Limit.Meas
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Signed.NinthId.Sel
import IntermittentField.Inviscid.Cells.Mean
import IntermittentField.Signed.Rep.Linear

/-!
# The event "`u⁰₀[e]` is constant on `A_*`" is null-measurable

`sections/07-inviscid.tex:297-300`. Almost surely `u⁰₀[e]` is the uniform limit of the viscous solutions `u^ν₀[e]`, so
`M(A_*; u⁰₀[e]) = lim_k M(A_*; u^{1/(k+1)}₀[e])` is a.e. measurable (`exosc_measurable_oscillation`,
`exosc_tendsto_oscillation`), and the constancy event is a.s. `{M = 0}`.
-/

public section

open MeasureTheory Homogenization Filter Topology DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

/-- **Measurability of the constancy event** (07:297-300): for `γ ≤ γ_A`, a rotation-invariant shell model and
every `e`, the event that `u⁰₀[e]` is constant on `A_*` is null-measurable. -/
theorem cnproof_nullMeasurable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e : Vec d,
        NullMeasurableSet {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a}
          M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsel⟩ := cnid_selection d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e ↦ ?_⟩
  set U : Set (Vec d) := cube 0 (-2) with hU
  have hdom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := cube_isDomain _ _
  have hsub : U ⊆ cube (0 : Vec d) 0 := fun x hx ↦ by
    have := ivcells_cube_two_subset hx
    exact this
  have hfin : volume U ≠ ⊤ := hdom.2.1.measure_lt_top.ne
  have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hfin
  let fν : {v : ℝ // 0 < v} → (ℤ → ShellField d) → Vec d → ℝ := fun ν ω ↦
    TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) e 0
  let ν : ℕ → {v : ℝ // 0 < v} := fun j ↦ ⟨1 / ((j : ℝ) + 1), by positivity⟩
  have hseq : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  have hℓ : Continuous fun x : Vec d ↦ vecDot e x := by unfold vecDot; fun_prop
  have hmem : ∀ ν ω, MemLp (fν ν ω) 2 (volume.restrict U) := fun ν ω ↦
    (exosc_memLp_of_continuous (measurableSet_cube _ _) hdom.2.1 hℓ).add
      ((Lp.memLp (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) e 0))).mono_measure
          (Measure.restrict_mono_set _ hsub))
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun j ↦ cubeOscillation U 0 (fν (ν j) ω)) atTop
      (𝓝 (cubeOscillation U 0 (inviscidSolution 0 e ω))) := by
    filter_upwards [hsel γ hγ hle M hM hrot] with ω hω
    obtain ⟨hc, -, hl⟩ := hω.1 e
    exact (exosc_tendsto_oscillation (measurableSet_cube _ _) hpos hfin hsub 0 (hmem · ω)
      (exosc_memLp_of_continuous (measurableSet_cube _ _) hdom.2.1 hc) hl).comp hseq
  have hmeas : AEMeasurable (fun ω ↦ cubeOscillation U 0 (inviscidSolution 0 e ω)) M.P.toMeasure :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j ↦
      (exosc_measurable_oscillation (measurableSet_cube _ _) hdom.2.1 hpos hsub e 0 (ν j)).aemeasurable) hlim
  have hnm := hmeas.nullMeasurableSet_preimage (measurableSet_singleton (0 : ℝ))
  refine hnm.congr ?_
  filter_upwards [hsel γ hγ hle M hM hrot] with ω hω
  exact propext (cnproof_const_iff_osc hdom.1 hdom.2.1 hdom.2.2 0 (hω.1 e).1).symm
