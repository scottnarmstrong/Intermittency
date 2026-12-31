module

public import SpontaneousStochasticity.Holderlocal.CutoffIndex
public import SpontaneousStochasticity.Blocks.ClassMembership
public import SpontaneousStochasticity.Grad.MeanDefect
import Algsuperdiff.Section3.Provider.BadEvents.LambdaCovariance
import Algsuperdiff.Section3.Provider.Multiscale.BigLambdaSensitivity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The translated ellipticity moment at the larger window -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization (Vec TriadicCube originCube descendantsAtScale triadicCubeShift)
open Homogenization.Book.Ch02 MeasureTheory Filter CoarseObservables Grad
open Algsuperdiff.Section3
open scoped ENNReal BigOperators Topology

private theorem holderlocal_Z_nonneg {d : ℕ} [NeZero d] (W : TriadicCube d)
    (a : TriadicCoeffFamily d) (s : {v : ℝ // 0 < v}) :
    0 ≤ relativeCoarseEllipticity W a (1 / 64) s := by
  unfold relativeCoarseEllipticity
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr s.2.le) (LambdaSq_finite_nonneg W a (by norm_num) le_rfl))
    (mul_nonneg s.2.le (inv_nonneg.mpr (lambdaSq_finite_nonneg W a (by norm_num) le_rfl)))

private theorem holderlocal_index_norm_of_tile_norms {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (J : Finset I) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A B : ℝ} (hA : 0 ≤ A)
    {f : Ω → ℝ} {g : I → Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ ω, 0 ≤ f ω)
    (hg : ∀ i ∈ J, eLpNorm (g i) p μ ≤ ENNReal.ofReal B)
    (hdom : ∀ ω, f ω ≤ A * ∑ i ∈ J, g i ω) :
    eLpNorm f p μ ≤ ENNReal.ofReal (A * (J.card : ℝ) * B) := by
  have hnorm := eLpNorm_mono_real (p := p) (g := fun ω => A • (∑ i ∈ J, g i ω)) hf
    (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ ω)]; exact hdom ω)
  calc
    _ ≤ eLpNorm (A • ∑ i ∈ J, g i) p μ := by
      rw [show (A • ∑ i ∈ J, g i) = (fun ω => A • ∑ i ∈ J, g i ω) by
        funext ω
        rw [Pi.smul_apply, Finset.sum_apply]]
      exact hnorm
    _ = ENNReal.ofReal A * eLpNorm (∑ i ∈ J, g i) p μ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hA]
    _ ≤ ENNReal.ofReal A * ∑ i ∈ J, eLpNorm (g i) p μ :=
      mul_le_mul' le_rfl (eLpNorm_sum_le hp)
    _ ≤ ENNReal.ofReal A * ∑ _i ∈ J, ENNReal.ofReal B :=
      mul_le_mul' le_rfl (Finset.sum_le_sum hg)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hA, mul_assoc]

/-- The order-32 lower ellipticity moment on the larger window.
The hypothesis for `e.cutoff.fc` copies
`SpontaneousStochasticity.Composite.cutoff_fields_own_scale`. -/
theorem holderlocal_index_moment_cond (d : ℕ) [NeZero d] (cstar : ℝ) (_hcstar : 0 < cstar)
    (hcutoff :
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
          (hP : ShellLaw d γ cstar P) (r : ℤ) (ν : {v : ℝ // 0 < v})
          (adjoint : Bool) (z : Vec d) (p : ℝ), 1 ≤ p →
          let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
          let μ := if adjoint then shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)
            else shellSkewCoeffLaw P ν.1 hκ
          let M := cutoffABKModel P hP ν
          let T := Cutoff.translateCutoffSample z ∘ (if adjoint then Cutoff.negateCutoffSample else id)
          let S := effectiveDiffusivity P hP r ν
          shellEffectiveConductivity μ = S.1 ∧ Tendsto (shellMeanDefect μ) atTop (𝓝 0) ∧
          shellMeanDefect μ r ≤ C * γ ∧
          eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
            (Cutoff.coefficientCutoffTriadicCoeffFamily M r (T ω)) (1 / 64) S)
            (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal (C * p ^ 4)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d),
        eLpNorm (holderlocalInverseEllipticity hP ν m z) 32 P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, γ₀, hC₀, hg, hg₀, hcut⟩ := hcutoff
  obtain ⟨A, hA, htiles⟩ := holderlocal_index_le_tile_max (d := d)
  let B := C₀ * (32 : ℝ) ^ 4
  refine ⟨A * (3 : ℝ) ^ (2 * d) * B, γ₀, by dsimp [B]; positivity, hg, hg₀, ?_⟩
  intro γ hγ hsmall P hP m ν z
  let M := cutoffABKModel P hP ν
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let Q := originCube d (m + 2)
  let J := descendantsAtScale Q m
  let S := effectiveDiffusivity P hP m ν
  let a (ω : Cutoff.CutoffSample d) :=
    Cutoff.coefficientCutoffTriadicCoeffFamily M m (Cutoff.translateCutoffSample z ω)
  let f := holderlocalInverseEllipticity hP ν m z
  let g (W : TriadicCube d) (ω : Cutoff.CutoffSample d) := relativeCoarseEllipticity W (a ω) (1 / 64) S
  have he : MeasurableEmbedding (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have hmap : Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) μ = P.toMeasure :=
    Cutoff.map_cutoffSampleLaw_val M
  have hf : Measurable f := by
    have hh := measurable_holderlocal_lambdaSq ν m z (by norm_num : (0 : ℝ) < 1 / 4)
      (q := .finite 2) (by norm_num [MultiscaleExponent.IsAdmissible])
    exact (measurable_const.mul hh.inv).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hg (W : TriadicCube d) (hW : W ∈ J) : eLpNorm (g W) 32 μ ≤ ENNReal.ofReal B := by
    have hw : W.scale = m := Homogenization.descendant_scale_eq_of_mem_descendantsAtScale hW
    let H := fun ω : Cutoff.CutoffSample d =>
      relativeCoarseEllipticity (originCube d m) (Cutoff.coefficientCutoffTriadicCoeffFamily M m
        (Cutoff.translateCutoffSample (triadicCubeShift W) ω)) (1 / 64) S
    have hH : eLpNorm H 32 μ ≤ ENNReal.ofReal B := by
      have hh := (hcut γ hγ hsmall P hP m ν false (triadicCubeShift W) 32 (by norm_num)).2.2.2
      simpa only [Bool.false_eq_true, ite_false, Function.comp_id, ENNReal.ofReal_ofNat] using hh
    have hT : MeasurePreserving (Cutoff.translateCutoffSample z) μ μ :=
      ⟨Cutoff.measurable_translateCutoffSample z, Cutoff.map_translateCutoffSample_cutoffSampleLaw M z⟩
    have hHM := (memLp_iff.mpr (hH.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
    have hcov : g W = H ∘ Cutoff.translateCutoffSample z := by
      funext ω
      dsimp only [g, relativeCoarseEllipticity, a, H, Function.comp_def]
      rw [Provider.Multiscale.LambdaSq_cutoff_translateCutoffSample,
        Provider.BadEvents.lambdaSq_cutoff_translateCutoffSample, hw]
    rw [hcov, eLpNorm_comp_measurePreserving hHM hT]
    exact hH
  have hJ : J.Nonempty := Homogenization.descendantsAtScale_nonempty Q (by
    change m ≤ m + 2; omega)
  have hdom (ω : Cutoff.CutoffSample d) : f ω.1 ≤ A * ∑ W ∈ J, g W ω := by
    change S.1 * (lambdaSq Q (1 / 4) (.finite 2) (holderlocalCoeffFamily ν m z ω.1))⁻¹ ≤ _
    rw [holderlocal_lambdaSq_eq_cutoff hP ν m z ω Q Set.Subset.rfl]
    refine (htiles m (a ω) S).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    exact finsetSupReal_le J hJ (fun W hW =>
      Finset.single_le_sum (f := fun W => g W ω) (fun W _ => holderlocal_Z_nonneg W (a ω) S) hW)
  have hcard : J.card = 3 ^ (2 * d) := by
    change (descendantsAtScale Q m).card = _
    rw [Homogenization.descendantsAtScale_eq_descendantsAtDepth Q (by change m ≤ m + 2; omega)]
    have hh : (Q.scale - m).toNat = 2 := by change (m + 2 - m).toNat = 2; omega
    rw [hh, Homogenization.descendantsAtDepth_card, ← pow_mul, Nat.mul_comm]
  change eLpNorm f 32 P.toMeasure ≤ _
  rw [← hmap, he.eLpNorm_map_measure]
  have h := holderlocal_index_norm_of_tile_norms J (by norm_num : (1 : ℝ≥0∞) ≤ 32)
    hA.le ((hf.comp he.measurable).aestronglyMeasurable)
    (fun ω => (holderlocalInverseEllipticity_pos hP ν m z ω.1).le) hg hdom
  rwa [hcard, Nat.cast_pow, Nat.cast_ofNat] at h

end SpontaneousStochasticity.Holderlocal
