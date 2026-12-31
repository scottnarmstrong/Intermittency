module

public import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
public import AnomalousScaling.Frozen.Defs.IsShellModel
import SpontaneousStochasticity.Reversal.Mean
import SpontaneousStochasticity.Frozen.ViscousPathFamilyProperties
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import IntermittentField.Inviscid.Bridge.Cutoff

/-!
# Kernel measurability of the cutoff diffusion (*Lagrangian intermittency*, Lemma 7.3, 07:64–69)

`(ω, x) ↦ 𝖯^x_ω` is a measurable kernel from `Ω × ℝ^d` to `C([0,∞); ℝ^d)`: on `Ω_♮` it is the
measurable family of SS Proposition 7.7(a) (`viscousPathFamily_properties`) composed with
`ω ↦ ω^{(m)}`, and off `Ω_♮` it is the constant path.
-/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity AnomalousScaling
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Homogenization IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- `ω ↦ ω^{(m)}` is measurable. -/
theorem measurable_truncateShells (m : ℤ) :
    Measurable (truncateShells (d := d) m) := by
  refine Measurable.of_eval fun k ↦ ?_
  unfold truncateShells
  by_cases h : k ≤ m
  · simpa only [h, ite_true] using measurable_pi_apply k
  · simpa only [h, ite_false] using measurable_const

/-- The laws `𝖯^x_ω` are a measurable kernel in `(ω, x)` (Lemma 7.3, first assertion, Lemma 10.2),
with the Giry σ-algebra on measures on path space; no model hypothesis is needed since `Ω_♮` is
measurable. -/
theorem measurable_cutoffDiffusion_omegaReg {γ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      (cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure) := by
  classical
  obtain ⟨L, hL, hmeas, -⟩ := viscousPathFamily_properties hd hγ ν
  have hset : MeasurableSet {p : (ℤ → ShellField d) × Vec d | p.1 ∈ OmegaReg d γ} :=
    measurable_fst (Model.omegaReg_measurableSet γ)
  have key : ∀ (p : (ℤ → ShellField d) × Vec d) (h : p.1 ∈ OmegaReg d γ),
      cutoffDiffusion hd hγ ν m p.1 p.2 =
        L ⟨truncateShells m p.1, truncateShells_mem_omegaReg m h⟩ p.2 := fun p h ↦
    ((cutoffDiffusion_spec hd hγ ν m p.1).1 h).2 _ (hL _) |>.symm ▸ rfl
  let S : Set ((ℤ → ShellField d) × Vec d) := {p | p.1 ∈ OmegaReg d γ}
  let f : S → Measure (ContinuousPath (Vec d)) := fun q ↦
    (L ⟨truncateShells m q.1.1, truncateShells_mem_omegaReg m q.2⟩ q.1.2).toMeasure
  have hf : Measurable f := by
    refine Reversal.measurable_reversal_toMeasure (S := S) ?_
    have hv : Measurable fun q : S ↦ (⟨truncateShells m q.1.1, truncateShells_mem_omegaReg m q.2⟩ :
        OmegaReg d γ) :=
      ((measurable_truncateShells m).comp (measurable_fst.comp measurable_subtype_coe)).subtype_mk
    exact hmeas.comp (hv.prodMk (measurable_snd.comp measurable_subtype_coe))
  have hconst : Measurable fun x : Vec d ↦
      (ContinuousMap.const NNReal x : ContinuousPath (Vec d)) := by
    exact (ContinuousMap.continuous_const' (X := NNReal)).measurable
  have hdite := Measurable.dite (s := S) hf
    (g := fun q : (Sᶜ : Set _) ↦ Measure.dirac (ContinuousMap.const NNReal q.1.2))
    (Measure.measurable_dirac.comp (hconst.comp (measurable_snd.comp measurable_subtype_coe))) hset
  convert hdite using 1
  funext p
  split_ifs with hp
  · rw [key p hp]
  · rw [(cutoffDiffusion_spec hd hγ ν m p.1).2 hp p.2]
    rfl

/-- `(ω, x) ↦ 𝖯^x_{−ω}` is a measurable kernel, by composition with `(ω, x) ↦ (−ω, x)`. -/
theorem measurable_cutoffDiffusion_neg {γ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      (cutoffDiffusion hd hγ ν m (ShellField.negateSequence p.1) p.2).toMeasure) := by
  have h : Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      (ShellField.negateSequence q.1, q.2) :=
    (ShellField.measurable_negateSequence.comp measurable_fst).prodMk measurable_snd
  have h2 := (measurable_cutoffDiffusion_omegaReg hd hγ ν m).comp h
  exact h2

/-- The laws `𝖯^x_ω` are a measurable kernel in `(ω, x)` for a shell model. -/
theorem measurable_cutoffDiffusion (M : ABKModel d) {γ cstar : ℝ}
    (_hM : IsShellModel M γ cstar) (_hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      (cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure) :=
  measurable_cutoffDiffusion_omegaReg hd hγ ν m

/-- Expectations under the cutoff diffusion of a jointly measurable observable are measurable in
the parameters (the start, the sample and any further measurable parameter). -/
theorem measurable_lintegral_cutoffDiffusion (M : ABKModel d) {γ cstar : ℝ}
    (_hM : IsShellModel M γ cstar) (_hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {S : Type*} [MeasurableSpace S]
    {f : S → (ℤ → ShellField d) × Vec d} (hf : Measurable f)
    {Φ : S × ContinuousPath (Vec d) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun s ↦ ∫⁻ w, Φ (s, w) ∂(cutoffDiffusion hd hγ ν m (f s).1 (f s).2).toMeasure := by
  let κ : ProbabilityTheory.Kernel S (ContinuousPath (Vec d)) :=
    ⟨fun s ↦ (cutoffDiffusion hd hγ ν m (f s).1 (f s).2).toMeasure,
      (measurable_cutoffDiffusion_omegaReg hd hγ ν m).comp hf⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun s ↦ (cutoffDiffusion hd hγ ν m _ _).2⟩
  exact hΦ.lintegral_kernel_prod_right' (κ := κ)

end LagrangianIntermittency.Paths
