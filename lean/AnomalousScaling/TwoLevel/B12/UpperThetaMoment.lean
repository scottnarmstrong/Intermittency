module

public import AnomalousScaling.TwoLevel.B12.MatrixTerms
public import AnomalousScaling.TwoLevel.B12.UpperFitMoments
import AnomalousScaling.TwoLevel.B12.ResponseGradient
import AnomalousScaling.TwoLevel.B12.MatrixDecomposition
import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms

/-!
# The fresh-fit bound for the upper single-shell matrix

The dipole representation and the fit probability measure give the same
linear functional. This applies the two-average estimate to that matrix.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem integrable_fitSlopeMeasure_of_memLp {z : Vec d} {l : ℤ} {r : Fin d}
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube z l))) :
    Integrable f (fitSlopeMeasure z l r) := by
  let w (x : Vec d) := -LocalStability.readoutFlux z l (basisVec r) x r
  let ν := volume.restrict (cube z l)
  have hw : MemLp w 2 ν := ((memLp_pi_iff.1 (LocalStability.memLp_readoutFlux z l (basisVec r)) r).restrict _).neg
  have hm := hw.aemeasurable.ennreal_ofReal
  rw [fitSlopeMeasure, integrable_withDensity_iff_integrable_smul₀' hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hw' : MemLp (fun x ↦ (ENNReal.ofReal (w x)).toReal) 2 ν := by
    refine hw.abs.mono' hm.ennreal_toReal.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : 0 ≤ w x
    · rw [ENNReal.toReal_ofReal hx, Real.norm_eq_abs, Pi.abs_apply]
    · rw [ENNReal.ofReal_eq_zero.2 (le_of_not_ge hx), ENNReal.toReal_zero, norm_zero]
      exact abs_nonneg (w x)
  exact hw'.integrable_mul hf

/-- Single-shell contribution to the fresh fit, for either fitting cube in AZ 09:407–411. -/
theorem exists_psi2Norm_upperShellTheta_entry_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b y z : Vec d) (m L l k : ℤ), L ≤ k →
      cube z l ⊆ cube y L → cube y L ⊆ cube b m →
      ∀ (φ : Fin d → H10Function (cube b m)),
        (∀ r (v : H10Function (cube b m)),
          ∫ x in cube b m, vecDot ((φ r).toH1Function.grad x) (v.toH1Function.grad x) =
            ∫ x in cube z l, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * l)) *
              vecDot (basisVec r) (x - z) * v x) →
        ∀ (σ : ℝ), 0 < σ → ∀ r s : Fin d,
        psi2Norm (fun ω : ℤ → ShellField d ↦
          upperShellTheta σ (cube_isDomain b m) (cube y (L - 2))
            (fun r ↦ (φ r).toH1Function.grad) (ω k) r s) M.P.toMeasure ≤
          ENNReal.ofReal (C * σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + ((k - L : ℤ) : ℝ)) *
            (3 : ℝ) ^ (-(k - L))) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShell_childAverage_sub_le d
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM b y z m L l k hk hV hW φ hφ σ hσ r s
  let U := cube b m
  let I := cube y (L - 2)
  let V := cube z l
  let hU := cube_isDomain b m
  let g (r : Fin d) := (φ r).toH1Function.grad
  let R (j : ShellField d) (p : Vec d) := Fresh.oneShellMatrix hU j p r s
  let μ := fitSlopeMeasure z l r
  let ν := normalizedVolumeMeasureOn I
  have hIW : I ⊆ cube y L := by
    rw [show I = Metric.ball y ((3 : ℝ) ^ (L - 2) / 2) from azDipole_cube_eq_ball y _,
      show cube y L = Metric.ball y ((3 : ℝ) ^ L / 2) from azDipole_cube_eq_ball y _]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hI0 : 0 < volume I := ((cube_isDomain y (L - 2)).1.measure_pos _ (cube_isDomain y (L - 2)).2.2)
  have hIt : volume I ≠ ⊤ := (cube_isDomain y (L - 2)).2.1.measure_lt_top.ne
  let := isProbabilityMeasure_fitSlopeMeasure z l r
  let := isProbabilityMeasure_normalizedVolumeMeasureOn hI0.ne' hIt
  have hμ : ∀ᵐ x ∂μ, x ∈ cube y L := (ae_mem_cube_fitSlopeMeasure z l r).mono hV
  have hν : ∀ᵐ x ∂ν, x ∈ cube y L := by
    rw [show ν = normalizedVolumeMeasureOn I from rfl, normalizedVolumeMeasureOn_def]
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (cube_isDomain y (L - 2)).1.measurableSet |>.mono hIW)
  have hR (j : ShellField d) (S : Set (Vec d)) (hS : S ⊆ U) :
      MemLp (R j) 2 (volume.restrict S) :=
    (Fresh.memLp_oneShellMatrix hU j r s).mono_measure (Measure.restrict_mono hS le_rfl)
  have hRμ (j : ShellField d) : Integrable (R j) μ :=
    integrable_fitSlopeMeasure_of_memLp (hR j V (hV.trans hW))
  have hRν (j : ShellField d) : Integrable (R j) ν := by
    have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIt
    exact ((hR j I (hIW.trans hW)).integrable one_le_two).smul_measure (ENNReal.inv_ne_top.2 hI0.ne')
  have hθ (j : ShellField d) :
      upperShellTheta σ hU I g j r s = σ⁻¹ * ((∫ x, R j x ∂μ) - ∫ x, R j x ∂ν) := by
    let u := solutionZeroTrace U hU (fun _ ↦ σ • (1 : Mat d)) (const_isUniformlyElliptic hσ U) 0
      ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube b m (basisVec s))).toLp _)
    have hG : ∀ᵐ x ∂volume.restrict U,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) x r = σ⁻¹ * R j x :=
      (twoLevel_shellResponse_gradient_ae (z := b) (m := m) hσ j (basisVec s)).mono fun x hx ↦
        (congrFun hx r).trans (congrArg (σ⁻¹ * ·)
          (congrFun (Matrix.mulVec_single_one (Fresh.oneShellMatrix hU j x) s) r))
    rw [← upperShellTheta_entry_fit_sub_average (hV.trans hW) I (hIW.trans hW) φ hφ hσ j r s,
      mul_sub, Pi.sub_apply]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine (affineSlope_eq_integral_fitSlopeMeasure (isBox_cube b m).isDomain
        (hV.trans hW) u r).trans ?_
      rw [← integral_const_mul]
      exact integral_congr_ae ((withDensity_absolutelyContinuous (volume.restrict V) _).ae_le
        (ae_restrict_of_ae_restrict_of_subset (hV.trans hW) hG))
    · rw [show ∫ x, R j x ∂ν = volumeAverage I (R j) from integral_normalizedVolumeMeasureOn I (R j),
        volumeAverage, mul_left_comm, ← integral_const_mul]
      exact congrArg ((volume I).toReal⁻¹ * ·)
        (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hIW.trans hW) hG))
  change psi2Norm (fun ω : ℤ → ShellField d ↦ upperShellTheta σ hU I g (ω k) r s)
    M.P.toMeasure ≤ _
  rw [show (fun ω : ℤ → ShellField d ↦ upperShellTheta σ hU I g (ω k) r s) =
      (fun ω ↦ σ⁻¹ • ((∫ x, R (ω k) x ∂μ) - ∫ x, R (ω k) x ∂ν)) from funext fun ω ↦ hθ (ω k),
    psi2Norm_const_smul, abs_of_nonneg (inv_nonneg.2 hσ.le)]
  refine (mul_le_mul_right (h M γ cstar hM b y m L k hk hW r s μ ν hμ hν hRμ hRν) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  congr 1
  ring

end AnomalousScaling.TwoLevel
