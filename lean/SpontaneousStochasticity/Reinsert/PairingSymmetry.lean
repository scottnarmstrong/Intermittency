module

public import SpontaneousStochasticity.Diffstat.Viscosity
import SpontaneousStochasticity.Composite.GradientReflection
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Homogenization.Ambient.BlockMatrix

/-! # Averaging the restored stationary pairings by shell reflection -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Diffstat
open scoped ENNReal InnerProductSpace

private theorem reinsertion_cutoff_derivative {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (r : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNormSq e = 1)
    (Fp Fpt : ShellGradientL2 P) :
    let ap : ShellSequence d → Mat d := fun ω => ν.1 • (1 : Mat d) +
      (retainedShellSum r ∅ ∅ ω) 0
    IsShellStationaryGradient P ap e Fp →
    IsShellStationaryGradient P (fun ω => (ap ω).transpose) e Fpt →
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP r ⟨v, hv⟩ : ℝ) else 0
    let G (F : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    derivWithin S (Set.Ioi 0) ν.1 = ∫ ω, ⟪G Fp ω, G Fpt ω⟫_ℝ ∂P.toMeasure := by
  intro ap hp hpt S G
  let k := retainedShellSum_cutoff_isStationarySkewField hP r
  let kt := stationarySkewField_neg k
  have ht (ω : ShellSequence d) : (ap ω).transpose =
      ν.1 • (1 : Mat d) + -(retainedShellSum r ∅ ∅ ω) 0 := by
    change (ν.1 • (1 : Mat d) + (retainedShellSum r ∅ ∅ ω) 0).transpose = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      retainedShellSum_skew]
  have hpt' : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + -(retainedShellSum r ∅ ∅ ω) 0) e Fpt := by
    convert hpt using 1
    exact (funext ht).symm
  have hFp : Fp = stationaryCorrection hP k ν e :=
    (existsUnique_stationaryCorrection hP k ν e).unique hp
      (stationaryCorrection_spec hP k ν e)
  have hFpt : Fpt = stationaryCorrection hP kt ν e :=
    (existsUnique_stationaryCorrection hP kt ν e).unique hpt'
      (stationaryCorrection_spec hP kt ν e)
  have hd := (effectiveDiffusivity_hasDerivAt_energy hP r ν e he).1
  have hd' := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi (0 : ℝ) ν.1 ν.2)
  change derivWithin S (Set.Ioi 0) ν.1 =
    (∫ ω, ⟪G (stationaryCorrection hP k ν e) ω, G (stationaryCorrection hP kt ν e) ω⟫_ℝ
      ∂P.toMeasure) at hd'
  rw [← hFp, ← hFpt] at hd'
  exact hd'


/-- The order-one pairing of the restored gradients can be averaged over
both signs of the lower block, as in sections/05-contraction.tex:296. -/
theorem reinsertion_derivative_eq_signed_pairing {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (ν : {v : ℝ // 0 < v})
    (e : Vec d) (he : vecNormSq e = 1) (Fp Fpt Fm Fmt F₀ F₀t : ShellGradientL2 P) :
    let I := Finset.Ioc m (m + h₀)
    let ap : ShellSequence d → Mat d := fun ω => ν.1 • (1 : Mat d) +
      (retainedShellSum (m + h) ∅ ∅ ω) 0
    let am : ShellSequence d → Mat d := fun ω => ν.1 • (1 : Mat d) +
      (retainedShellSum (m + h) ∅ I ω) 0
    let a₀ : ShellSequence d → Mat d := fun ω => ν.1 • (1 : Mat d) +
      (retainedShellSum (m + h) I ∅ ω) 0
    IsShellStationaryGradient P ap e Fp →
    IsShellStationaryGradient P (fun ω => (ap ω).transpose) e Fpt →
    IsShellStationaryGradient P am e Fm →
    IsShellStationaryGradient P (fun ω => (am ω).transpose) e Fmt →
    IsShellStationaryGradient P a₀ e F₀ →
    IsShellStationaryGradient P (fun ω => (a₀ ω).transpose) e F₀t →
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP (m + h) ⟨v, hv⟩ : ℝ) else 0
    let G (F : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    ν.1 * derivWithin S (Set.Ioi 0) ν.1 =
      ν.1 / 2 * ((∫ ω, ⟪G Fp ω, G Fpt ω⟫_ℝ ∂P.toMeasure) +
        ∫ ω, ⟪G Fm ω, G Fmt ω⟫_ℝ ∂P.toMeasure) := by
  intro I ap am a₀ hp hpt hm hmt hNeutral hNeutralAdj S G
  have hd' := reinsertion_cutoff_derivative hP (m + h) ν e he Fp Fpt hp hpt
  rw [hd']
  let Q (F H : ShellGradientL2 P) (ω : ShellSequence d) :=
    (G F ω, G H ω, G F₀ ω, G F₀t ω)
  have hmap : Measure.map (Q Fp Fpt) P.toMeasure = Measure.map (Q Fm Fmt) P.toMeasure :=
    Composite.composite_block_gradient_reflection hP m h h₀ hh₀ hh ν e Fp Fpt Fm Fmt F₀ F₀t
      hp hpt hm hmt hNeutral hNeutralAdj
  have hg (F : ShellGradientL2 P) : Measurable (G F) :=
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable F)).measurable
  have hq (F H : ShellGradientL2 P) : Measurable (Q F H) :=
    (hg F).prodMk ((hg H).prodMk ((hg F₀).prodMk (hg F₀t)))
  let f (z : HilbertVec d × HilbertVec d × HilbertVec d × HilbertVec d) := ⟪z.1, z.2.1⟫_ℝ
  have hf : Continuous f := continuous_fst.inner (continuous_fst.comp continuous_snd)
  have h (F H : ShellGradientL2 P) :
      (∫ ω, ⟪G F ω, G H ω⟫_ℝ ∂P.toMeasure) =
        ∫ z, f z ∂Measure.map (Q F H) P.toMeasure :=
    (integral_map (hq F H).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable).symm
  rw [← (h Fm Fmt).trans ((congrArg (fun μ => ∫ z, f z ∂μ) hmap).symm.trans (h Fp Fpt).symm)]
  ring

end SpontaneousStochasticity.Reinsert
