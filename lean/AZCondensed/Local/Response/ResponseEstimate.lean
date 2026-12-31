module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import AZCondensed.Local.Response.Poincare
public import AZCondensed.Frozen.Defs.freshSolutionFun
import AZCondensed.Local.Response.Sobolev
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Mathlib.Analysis.MeanInequalitiesPow

/-! Deterministic combination of the fresh difference and its gradient fluctuation,
and its use under a moment integral. -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem oscillationScaled_congr_ae {U : Set (Vec d)} {f g : Vec d → ℝ} (j : ℤ)
    (hfg : f =ᵐ[volume.restrict U] g) : oscillationScaled j U f = oscillationScaled j U g := by
  have havg : volumeAverage U f = volumeAverage U g := by
    rw [volumeAverage, volumeAverage, integral_congr_ae hfg]
  unfold oscillationScaled
  rw [havg]
  congr 1
  apply normalizedL2On_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- The measured oscillation error about the coarse slope splits into the fresh
difference and a Poincaré error for the fresh solution. -/
theorem oscillationScaled_coarse_slope_le (M : ABKModel d) (m L : ℤ) (g : ℕ) (z : Vec d)
    (hsub : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (e : Vec d) :
    let V := cube z L
    let s := matVecMul (freshPairMatrix M 0 z m L ω) e
    oscillationScaled L V (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot s y) ≤
      oscillationScaled L V (fun y ↦ harmonicCubeFun M 0 m ω e y - freshSolutionFun M 0 m g ω e y) +
      (unitMeanZeroPoincareConst d * d) *
      normalizedL2On V (fun y ↦ vecNorm (e - s + matVecMul (freshTensor M 0 m g ω y) e)) := by
  have := neZero_of_model M
  intro V s
  obtain ⟨v, hv, hvg⟩ := exists_fresh_sub_affine_H1 M 0 z m L hsub g ω e s
  let f := fun y ↦ harmonicCubeFun M 0 m ω e y - freshSolutionFun M 0 m g ω e y
  have hU : IsOpen (cube (0 : Vec d) m) ∧ Bornology.IsBounded (cube (0 : Vec d) m) :=
    ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
  let u := solutionZeroTrace (cube (0 : Vec d) m) hU (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) e 0
  have hfeq : f = fun y ↦ ZeroTraceSobolev.toL2 u y -
      ZeroTraceSobolev.toL2 (freshSolutionZeroTrace M 0 m g ω e) y := by
    funext y
    dsimp only [f, harmonicCubeFun, solutionFun, freshSolutionFun, u]
    ring
  have hf : MemLp f 2 (volumeMeasureOn V) := by
    rw [hfeq]
    exact ((Lp.memLp (ZeroTraceSobolev.toL2 u)).sub
      (Lp.memLp (ZeroTraceSobolev.toL2 (freshSolutionZeroTrace M 0 m g ω e)))).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z L).2.1.measure_lt_top.ne
  have heq : (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot s y) =ᵐ[volume.restrict V]
      fun y ↦ f y + v.toFun y := by
    filter_upwards [hv] with y hy
    rw [hy]
    dsimp only [f]
    ring
  rw [oscillationScaled_congr_ae L heq]
  refine (oscillationScaled_add_le L hf v.memL2).trans (add_le_add_right ?_ _)
  have heqG := normalizedL2On_congr_ae
    (hvg.mono fun _ hy ↦ congrArg vecNorm hy)
  exact (oscillationScaled_le_cube_gradient z L v).trans_eq
    (congrArg (fun t ↦ unitMeanZeroPoincareConst d * d * t) heqG)

/-- The (L^q) budget of a sum follows from two individual bounds by convexity.
Only the second summand needs to be a.e. measurable for the lower integrals. -/
theorem lintegral_rpow_add_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ) {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hfB : (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) ≤ B)
    (hgB : (∫⁻ ω, g ω ^ q ∂μ) ^ (1 / q) ≤ B) :
    (∫⁻ ω, (f ω + g ω) ^ q ∂μ) ^ (1 / q) ≤ 2 * B := by
  have hq0 : 0 < q := by linarith
  rw [one_div, ENNReal.rpow_inv_le_iff hq0] at hfB hgB ⊢
  calc
    _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ (q - 1) * (f ω ^ q + g ω ^ q) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow (f ω) (g ω) hq
    _ ≤ (2 : ℝ≥0∞) ^ (q - 1) * (B ^ q + B ^ q) := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right' _ (hg.pow_const q)]
      gcongr
    _ = ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (1 : ℝ)) * B ^ q := by
      rw [ENNReal.rpow_one, mul_assoc, two_mul]
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg (q - 1) 1 (by linarith : 0 ≤ q - 1) (by norm_num : (0 : ℝ) ≤ 1),
        sub_add_cancel, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]

end AZCondensed.Local.Response
