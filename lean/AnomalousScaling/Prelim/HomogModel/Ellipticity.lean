module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Prelim.HomogModel.Observables
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import Algsuperdiff.Section3.Provider.Tail.TailAssembly
import Algsuperdiff.Section4.Provider.BoundsEaL.LambdaWindow
import Algsuperdiff.Section4.Provider.BoundsEaL.PerCubeFirstThird

/-! # Moments of the supremum of inverse coarse ellipticities -/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3 Algsuperdiff.Section4
open Algsuperdiff.Section4.Provider.GoodEvents
open scoped ENNReal

namespace AnomalousScaling.Prelim

/-- The second bound of AZ Lemma `l.pre.homog`(b). The supremum over all cutoffs
\(L ≥ m - 1\) is taken in \(ℝ≥0∞\) before the nonnegative integral. -/
theorem homog_lowerEllipticity_sup_moment (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (m : ℤ) (t : ℝ), t ∈ Set.Icc γ 1 →
          ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ)⁻¹ →
            ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x : Vec d,
              ∫⁻ ω, (⨆ L : {L : ℤ // m - 1 ≤ L},
                ENNReal.ofReal ((Annealed.sigmaBar M (m - 1) : ℝ) *
                  (lowerEllipticity t (.finite 2) R x m
                    (coeffField M.nu L ω).toFun)⁻¹)) ^ q ∂M.P.toMeasure ≤
                ENNReal.ofReal C ^ q := by
  let K := Support.cgEllipLowerConstant d
  have hK : 0 < K := Support.cgEllipLowerConstant_pos d
  obtain ⟨B, hB6, hB, hABK⟩ :=
    exists_allScalesInductionState_ge d (max K (cstar * Real.exp (K / (1 / 2))))
  have hB0 : 0 < B := (by norm_num : (0 : ℝ) < 6).trans_le hB6
  have hBK : K ≤ B := (le_max_left _ _).trans hB
  let E₀ := B * cstar⁻¹
  let a := K⁻¹ * E₀⁻¹ ^ 2
  have ha : 0 < a := by dsimp only [a, E₀]; positivity
  let D := gammaMomentConst (1 / 4) * (24 * a⁻¹ ^ 4)
  have hD : 0 ≤ D := by
    have := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 4)).le
    dsimp only [D]
    positivity
  let C := max 1 (K + D)
  have hC : 1 ≤ C := le_max_left _ _
  let gate := B⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp only [gate]; positivity
  refine ⟨C, min (1 / 4) gate, hC, ⟨lt_min (by norm_num) hgate, min_le_left _ _⟩,
    fun γ M hM hrot hg m t ht q hq hqC R hR x ↦ ?_⟩
  obtain ⟨hγ, hcs, _⟩ := hM
  have hγ0 : 0 < γ := hγ ▸ M.shellPrefix.gamma_pos
  have hg' : M.gamma ≤ B⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hγ, hcs]
    exact hg.trans (min_le_right _ _)
  obtain ⟨E, hEval, hEγ, hall⟩ := hABK M hg'
  have hE₀ : (E : ℝ) = E₀ := by rw [hEval, hcs]
  have hEB : Real.exp (K / (1 / 2)) ≤ (E : ℝ) := by
    rw [hE₀, show E₀ = B / cstar by exact (div_eq_mul_inv _ _).symm]
    exact (le_div_iff₀ hcstar).2 (by simpa only [mul_comm] using (le_max_right _ _).trans hB)
  obtain ⟨hstate, hbudget, hbudget'⟩ := coarseEllipticityBudget M hEval
    (by linarith only [hB6]) hEγ hall hEB m
  have htailScale := Provider.BoundsEaL.cgTailScale_le_half_gamma M hB6 hBK hg'
  rw [← hEval] at htailScale
  have hsmall : Real.exp (-(K⁻¹ * (E : ℝ)⁻¹ ^ 2 * M.gamma⁻¹)) ≤ M.gamma / 2 := htailScale
  have hwin : t ∈ Set.Icc
      (M.gamma / 2 + Real.exp (-(K⁻¹ * (E : ℝ)⁻¹ ^ 2 * M.gamma⁻¹))) 1 :=
    ⟨by linarith only [hsmall, ht.1, hγ], ht.2⟩
  have hAB := (Algsuperdiff.Frozen.Section3.coarse_ellipticity_bounds d).choose_spec.2
    M m E hstate (1 / 2) (by constructor <;> norm_num) hbudget hbudget'
      (CoarseEllipticityExponent.finite ⟨2, by norm_num⟩) t hwin
  obtain ⟨W, hW⟩ := hAB.1
  let Y : Cutoff.CutoffSample d → ℝ := fun ω ↦ max 0 (W ω)
  have hY0 (ω) : 0 ≤ Y ω := le_max_left _ _
  have hYm : Measurable Y := measurable_const.max hW.measurable_witness
  have hYt : IsBigOWith (Cutoff.cutoffSampleLaw M).toMeasure (gammaSigma (1 / 4)) Y
      (Real.exp (-(a * γ⁻¹))) := by
    have hw := hW.tail
    change IsBigOWith _ (gammaSigma ((1 - (1 / 2 : ℝ)) / 2)) W _ at hw
    rw [show (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 by norm_num, hE₀, hγ] at hw
    exact Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero (Real.exp_pos _) hw
  have hqγ : q ≤ γ⁻¹ := hqC.trans (inv_anti₀ hγ0 (le_mul_of_one_le_left hγ0.le hC))
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hqpow : q ^ (1 / 4 : ℝ)⁻¹ * Real.exp (-(a * γ⁻¹)) ≤ 24 * a⁻¹ ^ 4 := by
    rw [show (1 / 4 : ℝ)⁻¹ = (4 : ℝ) by norm_num, Real.rpow_ofNat]
    calc
      _ ≤ γ⁻¹ ^ 4 * Real.exp (-(a * γ⁻¹)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqγ _) (Real.exp_pos _).le
      _ ≤ γ⁻¹ ^ 4 * ((4 : ℕ).factorial * (a⁻¹ * γ) ^ 4) :=
        mul_le_mul_of_nonneg_left (homog_exp_neg_inv_le ha hγ0 4) (by positivity)
      _ = _ := by norm_num; field_simp
  have hYq := lintegral_rpow_le_of_isBigOWith_gammaSigma (by norm_num : (0 : ℝ) < 1 / 4)
    (Real.exp_pos _) hq hY0 hYm.aemeasurable hYt
  have hYbound : (∫⁻ ω, ENNReal.ofReal (Y ω) ^ q ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤
      ENNReal.ofReal D ^ q := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hY0 _) hq0]
    refine hYq.trans ?_
    have hR : gammaMomentConst (1 / 4) * q ^ (1 / 4 : ℝ)⁻¹ * Real.exp (-(a * γ⁻¹)) ≤
        D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hqpow (gammaMomentConst_pos (by norm_num)).le
    rw [ENNReal.ofReal_rpow_of_nonneg hD hq0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (by have := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 4)).le; positivity) hR hq0)
  have hshift := Provider.BoundsEaL.lintegral_rpow_const_add_le_of_moments
    hq hK.le hY0 hYm.aemeasurable hD hYbound
  have hprofile : lowerEllipticityProfile K M.gamma t
      (CoarseEllipticityExponent.finite ⟨2, by norm_num⟩) ≤ K := by
    change lowerEllipticityProfile K M.gamma t Algsuperdiff.Section3.Provider.Tail.exponentTwo ≤ K
    rw [Algsuperdiff.Section3.Provider.Tail.lowerEllipticityProfile_exponentTwo, mul_assoc, ← div_eq_mul_inv]
    have ht0 : 0 < t := hγ0.trans_le ht.1
    have hp : t ≤ 2 * t - M.gamma := by linarith only [ht.1, hγ]
    exact mul_le_of_le_one_right hK.le ((div_le_one (ht0.trans_le hp)).2 hp)
  obtain ⟨T, hT, hframe⟩ := exists_homogFrameSample M hrot hR x
  have ht0 : 0 < t := hγ0.trans_le ht.1
  have heq := ae_cutoffLowerEllipticityInv_homogFrame M m t ht0
    (CoarseEllipticityExponent.finite ⟨2, by norm_num⟩) hframe
  have hdom : ∀ᵐ ω ∂M.P.toMeasure,
      (⨆ L : {L : ℤ // m - 1 ≤ L},
        ENNReal.ofReal ((Annealed.sigmaBar M (m - 1) : ℝ) *
          (lowerEllipticity t (.finite 2) R x m (coeffField M.nu L ω).toFun)⁻¹)) ≤
        ENNReal.ofReal (K + Y (T ω)) := by
    filter_upwards [heq] with ω hω
    refine iSup_le fun L ↦ ENNReal.ofReal_le_ofReal ?_
    have h := hω L.val
    change _ = (lowerEllipticity t (.finite 2) R x m (coeffField M.nu L.val ω).toFun)⁻¹ at h
    rw [← h, mul_comm]
    exact (hW.dominates (T ω) L.val L.property).trans
      (add_le_add hprofile (le_max_right _ _))
  have hmeas : Measurable (fun ω : Cutoff.CutoffSample d ↦ ENNReal.ofReal (K + Y ω) ^ q) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.add hYm)).pow measurable_const
  refine (lintegral_mono_ae (hdom.mono fun _ hω ↦ ENNReal.rpow_le_rpow hω hq0)).trans ?_
  rw [hT.lintegral_comp hmeas]
  exact hshift.trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hq0)

end AnomalousScaling.Prelim
