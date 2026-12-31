module

public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Reinsert.Diff.FluxMoment
import SpontaneousStochasticity.Reinsert.Diff.FluxRealization
import SpontaneousStochasticity.Reinsert.Diff.MomentInputs
import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Reinsert.PairingCutoff
import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Energy.Kernels

/-! # The diffusivity comparison after restoring the lower shells -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks Diffstat
open Interfaces Interfaces.Blocksetup Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_flux_unit_direction {d : ℕ} (i : Fin d) :
    ‖HilbertVec.ofVec (basisVec i)‖ = 1 := by
  have h := HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec (basisVec i))
  rw [HilbertVec.toVec_ofVec, ← vecNormSq, vecNormSq_basisVec] at h
  nlinarith only [h, norm_nonneg (HilbertVec.ofVec (basisVec i))]

private theorem reinsertion_flux_abs_le_real {a b : ℝ} (hb : 0 ≤ b)
    (h : ENNReal.ofReal |a| ≤ ENNReal.ofReal b) : |a| ≤ b := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hb] using H

/-- The diffusivity estimate of Lemma l.reinsertion,
sections/05-contraction.tex:288–289. -/
theorem reinsertionDiffusivityStmt_holds : Interfaces.Reinsert.reinsertionDiffusivityStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg henergy
  obtain ⟨ζ, hζ, hζc, hζn, _, hζs, hζm⟩ := SpontaneousStochasticity.Energy.exists_block_radial_kernel d
  obtain ⟨Cf, hCf, HF⟩ := exists_reinsertion_localized_average_bound d hd ζ (hζ.of_le (by simp)) hζc
  obtain ⟨Cl, gl, hCl, hgl, _, HL⟩ :=
    exists_reinsertion_flux_realization d cstar hd hcstar Creg K1 cH hreg henergy
  obtain ⟨Ca, gm, hCa, hgm, hgm32, hgmReg, hgm8, HM⟩ :=
    exists_reinsertion_neutral_adjoint_moments d cstar hd hcstar Creg K1 cH hreg henergy
  let K := contractionBlockK K1 Creg cH
  have hK : 0 < K := henergy.2.2.1.trans_le (le_max_left _ _)
  let C := 2 * Cf * Cl * (1 + Ca) * K
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro c1 hc1 hc1K
  let g₀ := min gm gl
  have hg₀m : g₀ ≤ gm := min_le_left _ _
  have hg₀l : g₀ ≤ gl := min_le_right _ _
  have hreg₁ : 1 ≤ Creg := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  have hreg₀ : Creg * Real.sqrt g₀ + g₀ ≤ 1 / 4 :=
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₀m) (zero_le_one.trans hreg₁)) hg₀m).trans hgmReg
  have h8 : 8 * g₀ ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_left hg₀m (by norm_num)).trans hgm8
  refine ⟨g₀, lt_min hgm hgl, hg₀m.trans hgm32, hreg₀, h8, ?_⟩
  intro γ hg hg₀ P hP ν m h₀ hm h hh hh₀ hh₀₄
  have hr : IsContractionRegime γ Creg :=
    ⟨hg, hreg₁, (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₀)
      (zero_le_one.trans hreg₁)) hg₀).trans hreg₀,
      (mul_le_mul_of_nonneg_left hg₀ (by norm_num)).trans h8⟩
  have hb₄ : 4 * h₀ ≤ h := by
    rw [mul_comm]
    exact_mod_cast ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).1 hh₀₄)
  have hb : Energy.IsActiveEnergyBlock γ cstar ν K⁻¹ m c1 h₀ :=
    ⟨⟨hg, hcstar, hm⟩, hc1, hc1K, hh, hh₀, hb₄⟩
  let σ := effectiveDiffusivity P hP m ν
  have hσ : 0 < σ.1 := σ.2
  let β := Creg * Real.sqrt γ
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hreg₁) (Real.sqrt_nonneg _)
  have hβ₁ : β ≤ 1 / 4 := (le_add_of_nonneg_right hg.le).trans hr.2.2.1
  let i : Fin d := ⟨0, by omega⟩
  let e := basisVec i
  have he : ‖HilbertVec.ofVec e‖ = 1 := reinsertion_flux_unit_direction i
  let omitted := Finset.Ioc m (m + h₀)
  let κ (ω : ShellSequence d) := retainedShellSum (m + h) omitted ∅ ω
  let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
    (by omega) (by omega) false
  let hk (ω : ShellSequence d) := retainedShellSum_skew (m + h) omitted ∅ ω
  refine ⟨Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h), hκ, ?_⟩
  let hclass (s : Option Bool) := reinsertion_block_skew_class hP m h h₀
    (by omega) (by omega) s
  let F (s : Option Bool) := stationaryCorrection hP (hclass s) ν e
  have hF (s : Option Bool) := stationaryCorrection_spec hP (hclass s) ν e
  let Ft := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
  have hFt := stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν e
  have htrans (ω : ShellSequence d) : (ν.1 • (1 : Mat d) + κ ω 0).transpose =
      ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hk]
  have hFt' : IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft := by
    simp only [htrans]
    exact hFt
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let χ : Vec d → ℝ := fun x => (1 / 2 : ℝ) * ζ (((3 : ℝ) ^ m)⁻¹ • x)
  obtain ⟨hχ, hχc, _, hχs, hχm⟩ := reinsertion_pairing_cutoff ζ hζ hζc hζn hζs hζm m
  obtain ⟨w, v, δ, G, hw, hv, hLoad, hid⟩ :=
    HL γ (hg₀.trans hg₀l) hr P hP ν m c1 h₀ hb e he (vecNormSq_basisVec i) F hF Ft hFt χ hχ hχc hχs hχm
  let f (ω : ShellSequence d) := volumeAverage U (fun x => vecDot
    (((w ω) x - volumeAverage U (w ω).toFun) •
      (χ x • blockColumnDivergence (finiteShellIncrement ω m (m + h₀)) x +
        matVecMul (finiteShellIncrement ω m (m + h₀) x).transpose
          (fun i => (fderiv ℝ χ x) (basisVec i)))) ((v ω).grad x))
  obtain ⟨hA, hE⟩ := HM γ (hg₀.trans hg₀m) hr P hP ν m c1 h₀ hb e he Ft hFt'
  have hI := HF P hP ν σ m h₀ β hβ hβ₁ κ hk e Ft w v hv δ G hw hLoad.1 hA.1 hE.1
  have hh₀r : 0 ≤ (h₀ : ℝ) := by exact_mod_cast (show 0 ≤ h₀ by omega)
  have hbound : |∫ ω, f ω ∂P.toMeasure| ≤ Cf * σ.1 * (Cl * γ * (h₀ : ℝ)) * (1 + Ca) * K := by
    apply reinsertion_flux_abs_le_real (by positivity)
    refine hI.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul_right hLoad.2 _)
      (add_le_add le_rfl hA.2)) hE.2).trans_eq ?_)
    have hp : 0 ≤ Cf * σ.1 * (Cl * γ * (h₀ : ℝ)) := by positivity
    have hp' : 0 ≤ Cf * σ.1 * (Cl * γ * (h₀ : ℝ)) * (1 + Ca) := by positivity
    symm
    rw [ENNReal.ofReal_mul hp', ENNReal.ofReal_mul hp, ENNReal.ofReal_mul (mul_nonneg hCf.le hσ.le),
      ENNReal.ofReal_mul hCf.le, ENNReal.ofReal_mul (mul_nonneg hCl.le hg.le),
      ENNReal.ofReal_mul hCl.le, ENNReal.ofReal_add zero_le_one hCa.le, ENNReal.ofReal_one]
  change |(effectiveDiffusivity P hP (m + h) ν : ℝ) -
    shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)| ≤ C * γ * (h₀ : ℝ) * σ.1
  rw [show _ = 2 * ∫ ω, f ω ∂P.toMeasure from hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by
    dsimp only [C]
    ring)

end SpontaneousStochasticity.Reinsert
