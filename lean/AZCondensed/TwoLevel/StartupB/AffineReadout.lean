module

public import AZCondensed.Frozen.Defs.twoLevelSigma
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.TwoLevel.StartupB.Maximum
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Section3.Provider.Corrector.FreshShellDecorrelation

/-! # The affine fit of the difference of the two harmonic solutions -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem startup_affineSlope_harmonic_measurable (M : ABKModel d) (z x : Vec d) (m c : ℤ)
    (hsub : cube x c ⊆ cube z m) (ξ : (ℤ → ShellField d) → Vec d) (hξ : Measurable ξ) :
    Measurable (fun ω ↦ affineSlope x c (harmonicCubeFun M z m ω (ξ ω))) := by
  have := neZero_of_model M
  let U := cube z m
  let V := cube x c
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U hU (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) (ξ ω) 0
  have hw : StronglyMeasurable (fun ω ↦ ZeroTraceSobolev.toL2 (w ω)) :=
    ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable
      (startup_harmonic_correction_measurable M m hU ξ hξ)
  have hV : MeasurableSet V := (Model.cube_isDomain x c).1.measurableSet
  refine measurable_pi_iff.2 fun i ↦ ?_
  let t (y : Vec d) := y i - x i
  have ht : MemLp t 2 (volumeMeasureOn U) := by
    have hi : MemLp (fun y ↦ y i) 2 (volumeMeasureOn U) := by
      simpa only [vecDot_basisVec_left] using vecDot_memLp_cube (basisVec i) z m
    exact hi.sub (memLp_const (x i))
  have hti := ht.indicator hV
  let χ : ScalarL2 U := hti.toLp (V.indicator t)
  let A (ω : ℤ → ShellField d) := ∑ j : Fin d, ξ ω j * (∫ y in V, y j * t y)
  have hA : Measurable A := Finset.measurable_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp hξ).mul_const _)
  have hpair (ω : ℤ → ShellField d) :
      inner ℝ χ (ZeroTraceSobolev.toL2 (w ω)) = ∫ y in V, t y * ZeroTraceSobolev.toL2 (w ω) y := by
    rw [L2.inner_def]
    calc
      _ = ∫ y, (V.indicator t) y * ZeroTraceSobolev.toL2 (w ω) y ∂volumeMeasureOn U := by
        apply integral_congr_ae
        filter_upwards [hti.coeFn_toLp] with y hy
        rw [Real.inner_apply, show χ y = (V.indicator t) y from hy, mul_comm]
      _ = _ := by
        simp only [← Set.indicator_mul_left V t (ZeroTraceSobolev.toL2 (w ω) : Vec d → ℝ),
          integral_indicator hV]
        change (∫ y, _ ∂(volume.restrict U).restrict V) = _
        rw [Measure.restrict_restrict hV, Set.inter_eq_left.2 hsub]
  have hformula : (fun ω ↦ affineSlope x c (harmonicCubeFun M z m ω (ξ ω)) i) =
      fun ω ↦ (12 * (3 : ℝ) ^ (-2 * c) * (volume V).toReal⁻¹) *
        (A ω + inner ℝ χ (ZeroTraceSobolev.toL2 (w ω))) := by
    funext ω
    rw [hpair]
    have hlin := vecDot_memLp_cube (ξ ω) z m
    have hint₂ : Integrable (fun y ↦ t y * ZeroTraceSobolev.toL2 (w ω) y) (volume.restrict V) :=
      ((ht.mul (Lp.memLp (ZeroTraceSobolev.toL2 (w ω)))).integrable (le_refl 1)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hint₁ : Integrable (fun y ↦ t y * vecDot (ξ ω) y) (volume.restrict V) :=
      ((ht.mul hlin).integrable (le_refl 1)).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hm (j : Fin d) : MemLp (fun y ↦ y j) 2 (volumeMeasureOn U) := by
      simpa only [vecDot_basisVec_left] using vecDot_memLp_cube (basisVec j) z m
    have hlin' : (∫ y in V, t y * vecDot (ξ ω) y) = A ω := by
      simp only [A, vecDot, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun _ ↦ by ring
      · intro j _
        have hh := ((ht.mul (hm j)).integrable (le_refl 1)).mono_measure (Measure.restrict_mono hsub le_rfl)
        exact (hh.const_mul (ξ ω j)).congr (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)
    unfold affineSlope volumeAverageVec volumeAverage
    change 12 * (3 : ℝ) ^ (-2 * c) * ((volume V).toReal⁻¹ *
        (∫ y in V, (vecDot (ξ ω) y + ZeroTraceSobolev.toL2 (w ω) y) * t y)) = _
    have he : (fun y ↦ (vecDot (ξ ω) y + ZeroTraceSobolev.toL2 (w ω) y) * t y) =
        fun y ↦ t y * vecDot (ξ ω) y + t y * ZeroTraceSobolev.toL2 (w ω) y := by
      funext y
      ring
    rw [he, integral_add hint₁ hint₂, hlin']
    ring
  rw [hformula]
  exact (hA.add ((innerSL ℝ χ).continuous.comp_stronglyMeasurable hw).measurable).const_mul _

private theorem startup_affineSlope_harmonic_aemeasurable (M : ABKModel d) (z x : Vec d)
    (m c : ℤ) (hsub : cube x c ⊆ cube z m) (ξ : (ℤ → ShellField d) → Vec d)
    (hξ : AEMeasurable ξ M.P.toMeasure) :
    AEMeasurable (fun ω ↦ affineSlope x c (harmonicCubeFun M z m ω (ξ ω))) M.P.toMeasure := by
  refine (startup_affineSlope_harmonic_measurable M z x m c hsub (hξ.mk ξ) hξ.measurable_mk).aemeasurable.congr ?_
  exact hξ.ae_eq_mk.symm.mono fun ω hω ↦ congrArg (fun s ↦ affineSlope x c (harmonicCubeFun M z m ω s)) hω

/-- The matrix of affine-fit slopes is measurable up to a null set. -/
theorem startup_twoLevelSigma_aemeasurable (M : ABKModel d) (m L c : ℤ) (z z' : Vec d)
    (hWM : cube z L ⊆ cube 0 m) (hVW : cube z' c ⊆ cube z L)
    (hP : AEMeasurable (freshPairMatrix M 0 z m L) M.P.toMeasure) :
    AEMeasurable (twoLevelSigma M m L c z z') M.P.toMeasure := by
  refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
  let e : Vec d := Pi.single j 1
  let ξ (ω : ℤ → ShellField d) := matVecMul (freshPairMatrix M 0 z m L ω) e
  have hξ : AEMeasurable ξ M.P.toMeasure :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp_aemeasurable hP
  have h₁ := startup_affineSlope_harmonic_aemeasurable M 0 z' m c (hVW.trans hWM) (fun _ ↦ e) aemeasurable_const
  have h₂ := startup_affineSlope_harmonic_aemeasurable M z z' L c hVW ξ hξ
  have he (ω : ℤ → ShellField d) : affineSlope z' c (twoLevelDifference M m L z ω e) =
      affineSlope z' c (harmonicCubeFun M 0 m ω e) -
        affineSlope z' c (harmonicCubeFun M z L ω (ξ ω)) := by
    let U := cube z' c
    let : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 (Model.cube_isDomain z' c).2.1.measure_lt_top.ne
    let f := harmonicCubeFun M 0 m ω e
    let g := harmonicCubeFun M z L ω (ξ ω)
    have hF := (harmonicCubeFun_memLp M 0 m ω e).mono_measure (Measure.restrict_mono (hVW.trans hWM) le_rfl)
    have hG := (harmonicCubeFun_memLp M z L ω (ξ ω)).mono_measure (Measure.restrict_mono hVW le_rfl)
    funext k
    let t (y : Vec d) := y k - z' k
    have ht : MemLp t 2 (volume.restrict U) := by
      have hk : MemLp (fun y ↦ y k) 2 (volume.restrict U) := by
        simpa only [vecDot_basisVec_left] using vecDot_memLp_cube (basisVec k) z' c
      exact hk.sub (memLp_const (z' k))
    have hI₁ : Integrable (fun y ↦ f y * t y) (volume.restrict U) := (hF.mul ht).integrable (le_refl 1)
    have hI₂ : Integrable (fun y ↦ g y * t y) (volume.restrict U) := (hG.mul ht).integrable (le_refl 1)
    simp only [twoLevelDifference, affineSlope, Pi.smul_apply, Pi.sub_apply, volumeAverageVec, volumeAverage,
      smul_eq_mul, sub_mul]
    change 12 * (3 : ℝ) ^ (-2 * c) * ((volume U).toReal⁻¹ * (∫ y in U, f y * t y - g y * t y)) =
      12 * (3 : ℝ) ^ (-2 * c) * ((volume U).toReal⁻¹ * ∫ y in U, f y * t y) -
      12 * (3 : ℝ) ^ (-2 * c) * ((volume U).toReal⁻¹ * ∫ y in U, g y * t y)
    have hint : (∫ y in U, f y * t y - g y * t y) =
        (∫ y in U, f y * t y) - (∫ y in U, g y * t y) := integral_sub hI₁ hI₂
    rw [hint]
    ring
  change AEMeasurable (fun ω ↦ affineSlope z' c (twoLevelDifference M m L z ω e) i) _
  simp only [he]
  exact (measurable_pi_apply i).comp_aemeasurable (h₁.sub h₂)

/-- A deterministic bound on every entry of the affine slope of the two-scale
difference, affine in the norm of the upper fresh matrix. -/
theorem startup_twoLevelSigma_bound (M : ABKModel d) (m L c : ℤ) (z z' : Vec d)
    (hWM : cube z L ⊆ cube 0 m) (hVW : cube z' c ⊆ cube z L) :
    ∃ C > 0, ∀ ω, Book.Ch02.matrixOperatorNorm (twoLevelSigma M m L c z z' ω) ≤
      C * (1 + Book.Ch02.matrixOperatorNorm (freshPairMatrix M 0 z m L ω)) := by
  let V := cube z' c
  let U := cube z L
  let B₁ := (d : ℝ) * (‖(0 : Vec d)‖ + (3 : ℝ) ^ m / 2)
  let B₂ := (d : ℝ) * (‖z‖ + (3 : ℝ) ^ L / 2) * Real.sqrt d
  let K := 12 * (3 : ℝ) ^ (-2 * c) * ((3 : ℝ) ^ c / 2) * (B₁ + B₂)
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + (d : ℝ) ^ 2 * K, by positivity, fun ω ↦ ?_⟩
  let P := freshPairMatrix M 0 z m L ω
  let S := twoLevelSigma M m L c z z' ω
  have hP : 0 ≤ Book.Ch02.matrixOperatorNorm P := Book.Ch02.matrixOperatorNorm_nonneg _
  let : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z' c).2.1.measure_lt_top.ne
  have hv : 0 < (volume V).toReal := by
    change 0 < (volume (cube z' c)).toReal
    rw [Prelim.volume_cube_toReal]
    positivity
  have hentry (i j : Fin d) : |S i j| ≤ K * (1 + Book.Ch02.matrixOperatorNorm P) := by
    let e : Vec d := Pi.single j 1
    let f := harmonicCubeFun M 0 m ω e
    let g := harmonicCubeFun M z L ω (matVecMul P e)
    have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      by_cases hij : i = j
      · simp [e, hij]
      · simp [e, hij]
    have hPe : ‖matVecMul P e‖ ≤ Book.Ch02.matrixOperatorNorm P * Real.sqrt d := calc
      _ ≤ Book.Ch02.vecNorm (matVecMul P e) := Provider.Corrector.norm_le_vecNorm _
      _ ≤ _ := (Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm P e).trans
        (mul_le_mul_of_nonneg_left ((Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm e).trans
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) he)) hP)
    have hF := (harmonicCubeFun_continuousRepresentative M 0 m ω e).2
    have hG := (harmonicCubeFun_continuousRepresentative M z L ω (matVecMul P e)).2
    have hb : ∀ᵐ y ∂volume.restrict V, |(f y - g y) * (y i - z' i)| ≤
        ((3 : ℝ) ^ c / 2) * ((B₁ + B₂) * (1 + Book.Ch02.matrixOperatorNorm P)) := by
      filter_upwards [ae_restrict_mem (Model.cube_isDomain z' c).1.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (hVW.trans hWM) hF,
        ae_restrict_of_ae_restrict_of_subset hVW hG] with y hy hf hg
      have hf' : |f y| ≤ B₁ := by
        change shrinkingAverageLimit f y = f y at hf
        rw [← hf]
        exact (startup_harmonic_uniform_bound M 0 m ω e y (hWM (hVW hy))).trans
          (mul_le_of_le_one_right (by positivity : 0 ≤ B₁) he)
      have hg' : |g y| ≤ B₂ * Book.Ch02.matrixOperatorNorm P := by
        change shrinkingAverageLimit g y = g y at hg
        rw [← hg]
        refine (startup_harmonic_uniform_bound M z L ω (matVecMul P e) y (hVW hy)).trans ?_
        dsimp only [B₂]
        calc
          _ ≤ (d * (‖z‖ + (3 : ℝ) ^ L / 2)) * (Book.Ch02.matrixOperatorNorm P * Real.sqrt d) :=
            mul_le_mul_of_nonneg_left hPe (by positivity)
          _ = _ := by ring
      rw [abs_mul, mul_comm |f y - g y|]
      have hfg : |f y - g y| ≤ |f y| + |g y| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f y) (-g y)
      refine mul_le_mul ?_ (hfg.trans ((add_le_add hf' hg').trans ?_)) (abs_nonneg _) (by positivity)
      · have hy' := (Prelim.mem_cube_iff_coord.1 hy i).le
        linarith only [hy']
      · nlinarith only [hP, (show 0 ≤ B₂ by positivity), (show 0 ≤ B₁ by positivity),
          mul_nonneg (show 0 ≤ B₁ by positivity) hP]
    have hI := norm_integral_le_of_norm_le_const (μ := volume.restrict V)
      (f := fun y ↦ (f y - g y) * (y i - z' i)) (by simpa only [Real.norm_eq_abs] using hb)
    rw [Measure.real, Measure.restrict_apply_univ, Real.norm_eq_abs] at hI
    change |12 * (3 : ℝ) ^ (-2 * c) * ((volume V).toReal⁻¹ *
      (∫ y in V, (f y - g y) * (y i - z' i)))| ≤ _
    rw [abs_mul, abs_mul ((volume V).toReal⁻¹), abs_of_nonneg (by positivity : 0 ≤ 12 * (3 : ℝ) ^ (-2 * c)),
      abs_of_nonneg (inv_nonneg.mpr hv.le)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hv.le))
      (by positivity)).trans_eq ?_
    dsimp only [K]
    field_simp
  calc
    _ ≤ Book.Ch02.matrixFrobeniusNorm S := Book.Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |S i j| := Book.Ch02.matrixFrobeniusNorm_le_sum_abs_entries _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, K * (1 + Book.Ch02.matrixOperatorNorm P) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (d : ℝ) ^ 2 * K * (1 + Book.Ch02.matrixOperatorNorm P) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end AZCondensed.TwoLevel
