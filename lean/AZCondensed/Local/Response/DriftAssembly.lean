module

public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Local.Response.Homogeneity
import AZCondensed.Local.Response.ResponseEstimate
import AZCondensed.Model.Solution.SlopeLinearity
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Combining the response, affine defect and forcing moment budgets on a child cube. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem child_difference_oscillation_le (M : ABKModel d) (m L : ℤ)
    (z : Vec d) (hV : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (e : Vec d) :
    let V := cube z L
    let s := matVecMul (freshPairMatrix M 0 z m L ω) e
    oscillationScaled L V (twoLevelDifference M m L z ω e) ≤
      oscillationScaled L V (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot s y) +
      oscillationScaled L V (fun y ↦ harmonicCubeFun M z L ω s y - vecDot s y) := by
  intro V s
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z L).2.1.measure_lt_top.ne
  let f := fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot s y
  let g := fun y ↦ harmonicCubeFun M z L ω s y - vecDot s y
  have hf : MemLp f 2 (volumeMeasureOn V) :=
    ((harmonicCubeFun_memLp M 0 m ω e).mono_measure (Measure.restrict_mono hV le_rfl)).sub
      (vecDot_memLp_cube s z L)
  have hg : MemLp g 2 (volumeMeasureOn V) :=
    (harmonicCubeFun_memLp M z L ω s).sub (vecDot_memLp_cube s z L)
  have hfg : twoLevelDifference M m L z ω e = fun x ↦ f x + -g x := by
    funext x
    dsimp only [twoLevelDifference, f, g, Pi.sub_apply, s]
    ring
  rw [hfg]
  refine (oscillationScaled_add_le L hf hg.neg).trans_eq ?_
  have hneg : oscillationScaled L V (fun x ↦ -g x) = oscillationScaled L V g := by
    simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using
      oscillationScaled_of_ae_const_mul L (-1) (f := fun x ↦ -g x) (g := g)
        (Filter.Eventually.of_forall fun x ↦ (neg_one_mul (g x)).symm)
  change oscillationScaled L V f + oscillationScaled L V (fun x ↦ -g x) =
    oscillationScaled L V f + oscillationScaled L V g
  rw [hneg]

/-- Pull a nonnegative, finite scalar through an unnormalized moment. -/
theorem lintegral_rpow_const_mul_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) (c : ℝ≥0∞) (hc : c ≠ ∞) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, (c * f ω) ^ q ∂μ) ^ (1 / q) =
      c * (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- The probability budget of the two-level size from its three majorants.
The child affine budget comes from Cauchy–Schwarz. -/
theorem twoLevel_size_moment_le_of_majorants (M : ABKModel d) (m L : ℤ) (z : Vec d)
    (hV : cube z L ⊆ cube (0 : Vec d) m) (e : Vec d)
    {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    {E D S : (ℤ → ShellField d) → ℝ≥0∞}
    (hE : AEMeasurable E M.P.toMeasure) (hD : AEMeasurable D M.P.toMeasure) (hS : AEMeasurable S M.P.toMeasure)
    (hbound : (∫⁻ ω, (ENNReal.ofReal (oscillationScaled L (cube z L)
      (fun x ↦ harmonicCubeFun M 0 m ω e x -
        vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) x))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ B)
    (hchild : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (oscillationScaled L (cube z L)
      (fun x ↦ harmonicCubeFun M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x -
        vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) x)) ≤ S ω * E ω)
    (hprod : (∫⁻ ω, S ω ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)) *
      (∫⁻ ω, E ω ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)) ≤ B)
    (hdrift : ∀ᵐ ω ∂M.P.toMeasure,
      let u := harmonicCubeFun M 0 m ω e
      sizeDelta M L (cube z L) (fun x ↦ (u x - volumeAverage (cube z L) u) •
        skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x) ≤ D ω)
    (hdmom : (∫⁻ ω, D ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ B) :
    (∫⁻ ω,
      let u := harmonicCubeFun M 0 m ω e
      (ENNReal.ofReal (oscillationScaled L (cube z L) (twoLevelDifference M m L z ω e)) +
        sizeDelta M L (cube z L) (fun x ↦ (u x - volumeAverage (cube z L) u) •
          skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x)) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤ 4 * B := by
  have hq0 : 0 < q := by linarith
  let μ := M.P.toMeasure
  let V := cube z L
  let F (ω : ℤ → ShellField d) := ENNReal.ofReal (oscillationScaled L V
    (fun x ↦ harmonicCubeFun M 0 m ω e x - vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) x))
  have hH : (∫⁻ ω, (S ω * E ω) ^ q ∂μ) ^ (1 / q) ≤ B := by
    refine (ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hq0
      (show q < 2 * q by linarith) ?_ μ hS hE).trans hprod
    field_simp
    norm_num
  have hM : (∫⁻ ω, (F ω + S ω * E ω) ^ q ∂μ) ^ (1 / q) ≤ 2 * B :=
    lintegral_rpow_add_le_two_mul (hS.mul hE) hq hbound hH
  have hmain := lintegral_rpow_add_le_two_mul hD hq hM
    (hdmom.trans (by rw [two_mul]; exact le_add_of_nonneg_right (show 0 ≤ B from bot_le)))
  have hmain' : (∫⁻ ω, (F ω + S ω * E ω + D ω) ^ q ∂μ) ^ (1 / q) ≤ 4 * B := by
    simpa only [← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using hmain
  refine le_trans ?_ hmain'
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono_ae
  · filter_upwards [hchild, hdrift] with ω ho hd
    refine ENNReal.rpow_le_rpow (add_le_add ?_ hd) hq0.le
    refine (ENNReal.ofReal_le_ofReal (child_difference_oscillation_le M m L z hV ω e)).trans ?_
    rw [ENNReal.ofReal_add (oscillationScaled_nonneg _ _ _) (oscillationScaled_nonneg _ _ _)]
    exact add_le_add_right ho _

end AZCondensed.Local.Response
