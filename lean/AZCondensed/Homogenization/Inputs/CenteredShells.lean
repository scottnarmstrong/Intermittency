module

public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
public import Mathlib.MeasureTheory.Function.EssSup
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Homogenization.Inputs.CenteredShellNorms
import AZCondensed.Homogenization.Inputs.AtomMoments
import Algsuperdiff.Section4.Provider.BoundsEaL.GradBottomLayer
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.PrincipalResponseCentre
import Algsuperdiff.Section4.Provider.BoundsEaL.ValueSlotLinfty
import Algsuperdiff.Section4.Provider.BoundsEaL.ValueSlotMoment
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentEngine
import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import Homogenization.Geometry.Translation

/-! # Centered large-shell derivative moments -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Algsuperdiff.Section4.Provider.Annular Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem centered_shell_essSup_le [NeZero d] (z : Vec d) (m : ℤ)
    (g : ShellField d) :
    let Q := cube z m
    let W := (3 : ℝ) ^ (2 * m) *
      Algsuperdiff.Section4.Support.shellW1InfGradNorm m (ShellField.translate z g)
    essSup (fun x ↦ ENNReal.ofReal
      (matrixOperatorNorm (g x - volumeAverageMat Q g))) (volume.restrict Q) ≤
        ENNReal.ofReal (centeringConst d * W) ∧
    ENNReal.ofReal ((3 : ℝ) ^ m) * essSup (fun x ↦ ENNReal.ofReal
      (ShellField.matrixDerivativeNorm (ShellField.deriv g x))) (volume.restrict Q) ≤
        ENNReal.ofReal W ∧
    ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * essSup (fun x ↦ ENNReal.ofReal
      (ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv g x)))
        (volume.restrict Q) ≤ ENNReal.ofReal W := by
  intro Q W
  let R := originCube d m
  let g' := ShellField.translate z g
  have hQ : Q = translateSet z (openCubeSet R) := by
    ext x
    rw [mem_translateSet_iff_sub_mem]
    change x ∈ z +ᵥ openCubeSet R ↔ _
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [vadd_eq_add, sub_eq_add_neg, add_comm (-z) x]
  have hmem {x : Vec d} (hx : x ∈ Q) : x - z ∈ openCubeSet R :=
    (mem_translateSet_iff_sub_mem).mp (hQ ▸ hx)
  have hav : volumeAverageMat Q g = cubeAverageMat R g' := by
    ext i j
    change volumeAverage Q (fun x ↦ g x i j) = cubeAverage R (fun x ↦ g' x i j)
    rw [volumeAverage, cubeAverage, hQ, volume_translateSet_eq,
      volume_openCubeSet_eq_volume_cubeSet, volume_cubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    congr 1
    exact (setIntegral_comp_addRight_translateSet z (openCubeSet R) (fun x ↦ g x i j)).symm
  have haeme : ∀ᵐ x ∂volume.restrict Q, x ∈ Q :=
    ae_restrict_mem (isOpen_openCubeSet R |>.vadd z).measurableSet
  have hb₁ : ∀ x ∈ Q, (3 : ℝ) ^ m * ShellField.matrixDerivativeNorm (ShellField.deriv g x) ≤ W := by
    intro x hx
    have hd := matrixDerivativeNorm_deriv_le_localCubeDerivNorm m g' (hmem hx)
    rw [show ShellField.deriv g' (x - z) = ShellField.deriv g x by
      rw [ShellField.translate_deriv, sub_add_cancel]] at hd
    have hh := Algsuperdiff.Section4.Support.three_zpow_mul_localCubeDerivNorm_le_shellW1InfGradNorm m g'
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (3 : ℝ) ^ (2 * m) by positivity)
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show 2 * m + -m = m by omega] at hh'
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans hh'
  refine ⟨essSup_le_of_ae_le _ (haeme.mono fun x hx ↦ ?_), ?_, ?_⟩
  · have hb := matrixNorm_sub_cubeAverageMat_originCube_le m g' (hmem hx)
    rw [matrixNorm_eq_matrixOperatorNorm, ← hav] at hb
    rw [show g' (x - z) = g x by rw [ShellField.translate_apply, sub_add_cancel]] at hb
    exact ENNReal.ofReal_le_ofReal hb
  · have ha : 0 < (3 : ℝ) ^ m := by positivity
    refine (mul_le_mul' le_rfl (essSup_le_of_ae_le (ENNReal.ofReal (W / (3 : ℝ) ^ m))
      (haeme.mono fun x hx ↦ ENNReal.ofReal_le_ofReal
        ((le_div_iff₀ ha).2 (by simpa only [mul_comm] using hb₁ x hx))))).trans_eq ?_
    rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ ha.ne']
  · refine (mul_le_mul' le_rfl (essSup_le_of_ae_le (ENNReal.ofReal
      (Algsuperdiff.Section4.Support.shellW1InfGradNorm m g')) (haeme.mono fun x hx ↦ ?_))).trans_eq ?_
    · have hd := matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm m g' (hmem hx)
      rw [show ShellField.secondDeriv g' (x - z) = ShellField.secondDeriv g x by
        rw [ShellField.translate_secondDeriv, sub_add_cancel]] at hd
      exact ENNReal.ofReal_le_ofReal (hd.trans
        (Algsuperdiff.Section4.Support.localCubeSecondDerivNorm_le_shellW1InfGradNorm m g'))
    · rw [← ENNReal.ofReal_mul (by positivity)]

private theorem centered_shell_weighted_gauge [NeZero d] (M : ABKModel d) (z : Vec d)
    (m L : ℤ) (hmL : m ≤ L) :
    ∀ᵐ ω ∂(cutoffSampleLaw M).toMeasure,
      (3 : ℝ) ^ (2 * m) * Algsuperdiff.Section4.Support.shellW1InfGradNorm m
        (ShellField.translate z (shellIncrement ω.1 m L)) ≤
      Real.rpow 3 (2 * (m : ℝ)) * deepGradSeries m 0 (translateCutoffSample z ω) := by
  let T := translateCutoffSample z
  have hT : MeasurePreserving T (cutoffSampleLaw M).toMeasure (cutoffSampleLaw M).toMeasure :=
    ⟨measurable_translateCutoffSample z, map_translateCutoffSample_cutoffSampleLaw M z⟩
  filter_upwards [hT.quasiMeasurePreserving.ae (ae_tailLayerSum_le_tailSeriesGauge M m)]
    with ω hω
  have hg : ShellField.translate z (shellIncrement ω.1 m L) = shellIncrement (T ω).1 m L := by
    apply ShellField.ext
    intro x
    rw [translate_shellIncrement_apply, shellIncrement_apply,
      finiteShellIncrement_apply, finiteShellIncrement_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (ω.1 i) (x + z) = (ShellField.translate z (ω.1 i)) x
    exact (ShellField.translate_apply z (ω.1 i) x).symm
  rw [hg, ← Real.rpow_intCast, Int.cast_mul, Int.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (shellW1InfGradNorm_shellIncrement_le_tailLayerSum (T ω) m L).trans
    ((hω.1 m 0 L hmL).trans (tailSeriesGauge_le_deepGradSeries m (T ω)))

/-- The centered shell moment bound in the derivative coordinates of `ShellField`. -/
theorem centered_shell_derivatives_moment (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) (hcmax : cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), m < L → 1 ≤ q →
      let μ := volume.restrict (cube z m)
      let g := fun ω : ℤ → ShellField d ↦ shellIncrement ω m L
      let F₀ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
        (matrixOperatorNorm (finiteShellIncrement ω m L x - coarseShellAverage z m L ω))) μ
      let F₁ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
        (ShellField.matrixDerivativeNorm (ShellField.deriv (g ω) x))) μ
      let F₂ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
        (ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (g ω) x))) μ
      ENNReal.ofReal (sigmaBar M m)⁻¹ *
        ((∫⁻ ω, F₀ ω ^ q ∂M.P.toMeasure) ^ (1 / q) +
         ENNReal.ofReal ((3 : ℝ) ^ m) * (∫⁻ ω, F₁ ω ^ q ∂M.P.toMeasure) ^ (1 / q) +
         ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * (∫⁻ ω, F₂ ω ^ q ∂M.P.toMeasure) ^ (1 / q)) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨_, _, hscalar⟩ := sigmaBar_approximation d hd
  obtain ⟨A, δ, _, hδ, hδ4, hs⟩ := hscalar cstar hc hcmax
  let ρ := Real.rpow 3 (-(3 / 4 : ℝ))
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let b := gammaTriangleConst 2 * (1 - ρ)⁻¹
  have hb : 0 < b := mul_pos gammaTriangleConst_pos (inv_pos.mpr (sub_pos.mpr hρ))
  have hΓ := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)
  have hc0 := centeringConst_nonneg d
  let C := (centeringConst d + 2) * gammaMomentConst 2 * b *
    ((5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)))
  refine ⟨C, δ, by dsimp only [C]; positivity, hδ, hδ4, ?_⟩
  intro γ hγ hγδ M hM hI z m L q hmL hq μ g F₀ F₁ F₂
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let T := translateCutoffSample z
  have hT : MeasurePreserving T (cutoffSampleLaw M).toMeasure (cutoffSampleLaw M).toMeasure :=
    ⟨measurable_translateCutoffSample z, map_translateCutoffSample_cutoffSampleLaw M z⟩
  let Y : CutoffSample d → ℝ := fun ω ↦ Real.rpow 3 (2 * (m : ℝ)) * deepGradSeries m 0 ω
  let R := gammaMomentConst 2 * Real.sqrt q * (b * (3 : ℝ) ^ (γ * (m : ℝ)))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hY0 (ω) : 0 ≤ Y ω := mul_nonneg (Real.rpow_nonneg three_pos.le _)
    (tsum_nonneg fun i ↦ deepGradTerm_nonneg m 0 ω i)
  have hYm : Measurable Y := by
    apply Measurable.const_mul
    rw [show deepGradSeries m (0 : Fin d → ℤ) =
      (fun ω ↦ ∑' n : ℕ, gradLayerGauge m 0 ω (m + (n : ℤ))) from
        funext fun ω ↦ (tsum_natShift_gradLayerGauge_eq_deepGradSeries m 0 ω).symm]
    exact Algsuperdiff.Section4.Support.measurable_tsum_of_nonneg _
      (fun n ↦ measurable_gradLayerGauge m 0 (m + (n : ℤ)))
      (fun n ω ↦ gradLayerGauge_nonneg m 0 ω (m + (n : ℤ)))
  have hB : deepGradConst M ≤ b := by
    have hγ4 : M.gamma ≤ 1 / 4 := hM.1 ▸ hγδ.trans hδ4
    have h₂ : Real.rpow 3 (M.gamma - 1) ≤ ρ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ4])
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (sub_pos.mpr hρ) (sub_le_sub_left h₂ 1)) gammaTriangleConst_pos.le
  have htail := (isBigOWith_gammaSigma_deepGradSeries M m 0).mono_scale
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg three_pos.le (M.gamma * (m : ℝ))))
  rw [hM.1] at htail
  have hmoment := lintegral_ofReal_rpow_le_of_isBigOWith_gammaTwo (R := R)
    (mul_pos hb (Real.rpow_pos_of_pos three_pos _)) hq hY0 hYm.aemeasurable htail
      (show gammaTwoMomentBound q _ ≤ R from le_rfl)
  have hYnorm : (∫⁻ ω, ENNReal.ofReal (Y (T ω)) ^ q ∂(cutoffSampleLaw M).toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal R := by
    rw [hT.lintegral_comp (f := fun ω ↦ ENNReal.ofReal (Y ω) ^ q)
      ((ENNReal.measurable_ofReal.comp hYm).pow_const _)]
    simpa only [one_div, ENNReal.rpow_rpow_inv hq0.ne'] using
      ENNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / q)
  have hpoint : ∀ᵐ ω ∂(cutoffSampleLaw M).toMeasure,
      F₀ ω.1 ≤ ENNReal.ofReal (centeringConst d * Y (T ω)) ∧
      ENNReal.ofReal ((3 : ℝ) ^ m) * F₁ ω.1 ≤ ENNReal.ofReal (Y (T ω)) ∧
      ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * F₂ ω.1 ≤ ENNReal.ofReal (Y (T ω)) := by
    filter_upwards [centered_shell_weighted_gauge M z m L hmL.le] with ω hw
    have hg : (fun x ↦ (g ω.1) x) = finiteShellIncrement ω.1 m L :=
      funext (shellIncrement_apply ω.1 m L)
    have hA : coarseShellAverage z m L ω.1 = volumeAverageMat (cube z m) (g ω.1) := by
      rw [coarseShellAverage, min_eq_left hmL.le, ← hg]
    obtain ⟨h0, h1, h2⟩ := centered_shell_essSup_le z m (g ω.1)
    refine ⟨?_, h1.trans (ENNReal.ofReal_le_ofReal hw), h2.trans (ENNReal.ofReal_le_ofReal hw)⟩
    exact (show F₀ ω.1 ≤ _ by dsimp only [F₀]; rw [← hg, hA]; exact h0).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (centeringConst_nonneg d)))
  have he : MeasurableEmbedding (Subtype.val : CutoffSample d → _) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  rw [← map_cutoffSampleLaw_val M]
  simp_rw [he.lintegral_map]
  have hterm (f : CutoffSample d → ℝ≥0∞) (a b' : ℝ) (hb' : 0 ≤ b')
      (h : ∀ᵐ ω ∂(cutoffSampleLaw M).toMeasure,
        ENNReal.ofReal a * f ω ≤ ENNReal.ofReal (b' * Y (T ω))) :
      ENNReal.ofReal a * (∫⁻ ω, f ω ^ q ∂(cutoffSampleLaw M).toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (b' * R) := by
    have hroot := ENNReal.rpow_le_rpow
      (lintegral_mono_ae (h.mono fun ω hω ↦ ENNReal.rpow_le_rpow hω hq0.le))
      (by positivity : 0 ≤ 1 / q)
    simp_rw [ENNReal.ofReal_mul hb'] at hroot
    rw [cutoff_moment_mul_const _ ENNReal.ofReal_ne_top _ hq0,
      cutoff_moment_mul_const _ ENNReal.ofReal_ne_top _ hq0] at hroot
    rw [ENNReal.ofReal_mul hb']
    exact hroot.trans (mul_le_mul' le_rfl hYnorm)
  have h₀ := hterm (fun ω ↦ F₀ ω.1) 1 (centeringConst d)
    (centeringConst_nonneg d) (hpoint.mono fun ω hω ↦ by simpa only [ENNReal.ofReal_one, one_mul] using hω.1)
  have h₁ := hterm (fun ω ↦ F₁ ω.1) ((3 : ℝ) ^ m) 1 (by norm_num)
    (hpoint.mono fun ω hω ↦ by simpa only [one_mul] using hω.2.1)
  have h₂ := hterm (fun ω ↦ F₂ ω.1) ((3 : ℝ) ^ (2 * m)) 1 (by norm_num)
    (hpoint.mono fun ω hω ↦ by simpa only [one_mul] using hω.2.2)
  simp only [ENNReal.ofReal_one, one_mul] at h₀ h₁ h₂
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add h₀ h₁) h₂)).trans ?_
  have hi := (hs γ hγ hγδ M hM hI m).2.2
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  rw [← ENNReal.ofReal_add (mul_nonneg (centeringConst_nonneg d) hR) hR,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (centeringConst_nonneg d) hR) hR) hR,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (centeringConst d + 2) * gammaMomentConst 2 * b * Real.sqrt q *
        ((sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ))) := by dsimp [R]; ring
    _ ≤ (centeringConst d + 2) * gammaMomentConst 2 * b * Real.sqrt q *
        ((5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by rw [Real.sqrt_mul hq0.le]; dsimp [C]; ring

/-- Equation (3.19).
The value and two derivative norms of the centered increment have the asserted normalized moments. -/
theorem centered_shell_derivative_moments_le (d : ℕ) (hd : 2 ≤ d) :
    let matrixFieldLInf (Q : Set (Vec d)) (K : CoeffField d) :=
      essSup (fun x ↦ ENNReal.ofReal (matrixOperatorNorm (K x))) (volume.restrict Q)
    let matrixDerivativeLInf (Q : Set (Vec d)) (D : Vec d → ShellField.MatrixDerivative d) :=
      essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (D x))) (volume.restrict Q)
    let matrixSecondDerivativeLInf (Q : Set (Vec d))
        (D : Vec d → ShellField.MatrixSecondDerivative d) :=
      essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (D x)))
        (volume.restrict Q)
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → γ ≤ C⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ), m < L →
      let Q := cube z m
      let H := fun (ω : ℤ → ShellField d) x ↦
        Cutoff.finiteShellIncrement ω m L x - coarseShellAverage z m L ω
      AEMeasurable (fun ω ↦ matrixFieldLInf Q (H ω)) M.P.toMeasure ∧
      AEMeasurable (fun ω ↦ matrixDerivativeLInf Q (fderiv ℝ (H ω))) M.P.toMeasure ∧
      AEMeasurable (fun ω ↦ matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (H ω))))
        M.P.toMeasure ∧
      ∀ q : ℝ, 1 ≤ q →
      ENNReal.ofReal (sigmaBar M m)⁻¹ *
        ((∫⁻ ω, matrixFieldLInf Q (H ω) ^ q ∂M.P.toMeasure) ^ (1 / q) +
          ENNReal.ofReal ((3 : ℝ) ^ m) *
            (∫⁻ ω, matrixDerivativeLInf Q (fderiv ℝ (H ω)) ^ q ∂M.P.toMeasure) ^ (1 / q) +
          ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) *
            (∫⁻ ω, matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (H ω))) ^ q
              ∂M.P.toMeasure) ^ (1 / q)) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  intro matrixFieldLInf matrixDerivativeLInf matrixSecondDerivativeLInf cstar hc hcmax
  obtain ⟨C, δ, hC, hδ, _, hmoment⟩ := centered_shell_derivatives_moment d hd hc hcmax
  let B := max C δ⁻¹
  have hB := hC.trans_le (le_max_left C δ⁻¹)
  refine ⟨B, hB, ?_⟩
  intro γ hγ _ hγB M hM hI z m L hmL Q H
  have hγδ : γ ≤ δ := hγB.trans (by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) (le_max_right C δ⁻¹))
  have h₁ : (fun ω ↦ matrixDerivativeLInf Q (fderiv ℝ (H ω))) =
      (fun ω ↦ matrixDerivativeLInf Q (shellIncrement ω m L).deriv) :=
    funext fun ω ↦ congrArg (matrixDerivativeLInf Q) (centered_finiteShellIncrement_fderiv z m L ω).1
  have h₂ : (fun ω ↦ matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (H ω)))) =
      (fun ω ↦ matrixSecondDerivativeLInf Q (shellIncrement ω m L).secondDeriv) :=
    funext fun ω ↦ congrArg (matrixSecondDerivativeLInf Q)
      (centered_finiteShellIncrement_fderiv z m L ω).2
  refine ⟨(measurable_centered_shell_value_sup z m L hmL.le).aemeasurable, ?_, ?_, ?_⟩
  · rw [h₁]
    exact (measurable_centered_shell_derivative_sup z m L).aemeasurable
  · rw [h₂]
    exact (measurable_centered_shell_secondDerivative_sup z m L).aemeasurable
  intro q hq
  rw [congrArg (fun (f : (ℤ → ShellField d) → ℝ≥0∞) ω ↦ f ω ^ q) h₂,
    congrArg (fun (f : (ℤ → ShellField d) → ℝ≥0∞) ω ↦ f ω ^ q) h₁]
  have h := hmoment γ hγ hγδ M hM hI z m L q hmL hq
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.sqrt_nonneg _)))

end AZCondensed
