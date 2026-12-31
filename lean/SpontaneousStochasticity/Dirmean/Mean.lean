module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.CellError
import SpontaneousStochasticity.Dirmean.StationaryPairing
import SpontaneousStochasticity.Dirmean.StationaryEnergy
import SpontaneousStochasticity.Dirmean.StationaryPotential
import SpontaneousStochasticity.Dirmean.UniformEnergy
import SpontaneousStochasticity.Dirmean.SignedCorrector
import SpontaneousStochasticity.Dirmean.MeanData
import SpontaneousStochasticity.Dirmean.MeanAssembly
import SpontaneousStochasticity.Dirmean.PatchTest
import SpontaneousStochasticity.Dirmean.GlobalEnergy
import SpontaneousStochasticity.Dirmean.GoodDepth
import SpontaneousStochasticity.Fixed.FieldScalars
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import SpontaneousStochasticity.Dirmean.LocalPairing

/-! # Mean of the signed Dirichlet pairing matrix -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Diffstat Interfaces.Dirmean Pairing
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)
open scoped ENNReal InnerProductSpace

/-- The expected Dirichlet cell matrix equals the stationary viscosity
derivative matrix up to the fixed-cutoff error at the stated decay rate. -/
theorem dirichletMatrixMeanStmt_holds : dirichletMatrixMeanStmt := by
  intro d cstar Cψ hd hcstar hCψ Creg hreg
  let : NeZero d := ⟨by omega⟩
  obtain ⟨α, Cξ, γξ, hα, hα', hCξ, hγξ, _, Hξ⟩ :=
    exists_dirichlet_signed_corrector_moment d cstar hcstar
  obtain ⟨B_D, γ_D, hB_D, hγ_D, _, HD⟩ := dirichlet_local_energy_majorant d cstar hcstar
  obtain ⟨B_S, γ_S, hB_S, hγ_S, _, HS⟩ := exists_dirichlet_stationary_energy_majorant d cstar hcstar
  let B := max B_D B_S
  have hB : 0 < B := hB_D.trans_le (le_max_left _ _)
  obtain ⟨γ_E, C_E, hγ_E, hγ_E', hβlim, hC_E, HE⟩ :=
    exists_dirichlet_cell_error_bound d cstar Cψ B hcstar hCψ hB Creg hreg
  let γ₀ := min γ_E (min γξ (min γ_D γ_S))
  have hγ₀E : γ₀ ≤ γ_E := min_le_left _ _
  have hγ₀ξ : γ₀ ≤ γξ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₀D : γ₀ ≤ γ_D := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₀S : γ₀ ≤ γ_S := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  let C₄ := 2 * C_E * Cξ
  refine ⟨α, C₄, γ₀, hα, hα', by dsimp only [C₄]; positivity,
    lt_min hγ_E (lt_min hγξ (lt_min hγ_D hγ_S)), hγ₀E.trans hγ_E',
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ₀E) hCreg).trans hβlim, ?_⟩
  intro γ hγ hsmall P hP ν m k hk n Q U s κ A ψ hψ i j e e' w wt hw f hκ F H₀ σderiv
  have hk₃ := dirichlet_scale_ge_three hd hk
  let G : {M : MeasurableSpace (ShellSequence d) // M ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel (d := d) (Set.Iic m)⟩
  let κt (ω : ShellSequence d) (x : Vec d) := -κ ω x
  let At (ω : ShellSequence d) (x : Vec d) := ν.1 • (1 : Mat d) + κt ω x
  let hκt := stationarySkewField_neg hκ
  let H := stationaryCorrection hP hκt ν e'
  let F' := stationaryCorrection hP hκ ν e'
  obtain ⟨hfield, _, hAm, hAtm, hAt⟩ := dirichlet_pure_cutoff_data hP ν m
  have hAt₀ : (fun ω x => (A ω x).transpose) = At := hAt
  have htranspose (ω : ShellSequence d) : (fun x => (A ω x).transpose) = At ω := congrFun hAt₀ ω
  have hAmt : Measurable (Function.uncurry At) := hAt₀ ▸ hAtm
  have hw₁ : ∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (A ω) e (w ω) :=
    hw.mono fun _ h => h.1
  have hw₂ : ∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (At ω) e' (wt ω) :=
    hAt₀ ▸ (hw.mono fun _ h => h.2)
  have he : vecNormSq e = 1 := vecNormSq_basisVec i
  have he' : vecNormSq e' = 1 := vecNormSq_basisVec j
  have he₁ : ‖HilbertVec.ofVec e‖ = 1 := by
    have hh : ‖HilbertVec.ofVec e‖ ^ 2 = 1 := by rw [HilbertVec.norm_sq_eq_vecDot]; exact he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow _).symm)
  obtain ⟨u, hu⟩ := exists_dirichlet_stationary_potential hP hκ ν e F
    (stationaryCorrection_spec hP hκ ν e) n
  obtain ⟨ut, hut⟩ := exists_dirichlet_stationary_potential hP hκt ν e' H
    (stationaryCorrection_spec hP hκt ν e') n
  obtain ⟨u', hu'⟩ := exists_dirichlet_stationary_potential hP hκ ν e' F'
    (stationaryCorrection_spec hP hκ ν e') n
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  obtain ⟨X, hXm, hXe⟩ := exists_dirichlet_stationary_gradient_class hP Q e F
  obtain ⟨Xt, hXtm, hXte⟩ := exists_dirichlet_stationary_gradient_class hP Q e' H
  have hXu : ∀ᵐ ω ∂P.toMeasure, (X ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (u ω).grad := by
    filter_upwards [hXe, hu] with ω hx hω
    exact hω.2.1.symm ▸ hx
  have hXut : ∀ᵐ ω ∂P.toMeasure, (Xt ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (ut ω).grad := by
    filter_upwards [hXte, hut] with ω hx hω
    exact hω.2.1.symm ▸ hx
  obtain ⟨V, hVm, hVw, hVX, hweak⟩ := dirichlet_difference_data hκ ν n e he w u hAm
    (hw₁.and (hu.mono fun _ h => h.1)) X hXu
  obtain ⟨Vt, hVtm, hVtw, hVXt, hweakt⟩ := dirichlet_difference_data hκt ν n e' he' wt ut hAmt
    (hw₂.and (hut.mono fun _ h => h.1)) Xt hXut
  let t := Cξ * (3 : ℝ) ^ (-α * (k : ℝ))
  have ht : 0 < t := by dsimp only [t]; positivity
  obtain ⟨_, hξm, hξtm, hξ, hξt, _⟩ := Hξ γ hγ (hsmall.trans hγ₀ξ) P hP ν m k (by omega)
    e e' he he' w wt u ut (by
      filter_upwards [hw, hu, hut] with ω ⟨hw, hwt⟩ ⟨hu, hug, huc⟩ ⟨hut, hutg, hutc⟩
      refine ⟨hw, hwt, hu, ?_, hug, hutg, huc, hutc⟩
      change IsDivFormWeakSolutionOn (fun x => (A ω x).transpose) Q (ut ω) 0
      rw [htranspose ω]
      exact hut)
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hξm.aestronglyMeasurable,
    ENNReal.toReal_ofNat] at hξ
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hξtm.aestronglyMeasurable,
    ENNReal.toReal_ofNat] at hξt
  simp only [show m + k + 2 - 1 = m + k + 1 by omega] at hξ hξt
  let W := openCube (0 : Vec d) ((2 / 3) * (3 : ℝ) ^ (m + k))
  let J := fun z : Vec d => openCube z ((3 : ℝ) ^ (m + 2))
  have hlocal_w (z : Vec d) (hz : (openCube z ((3 : ℝ) ^ m) ∩ W).Nonempty) :
      ∃ Y : ShellSequence d → ℝ, AEStronglyMeasurable Y P.toMeasure ∧
        eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B ∧
        ∀ᵐ ω ∂P.toMeasure, Interfaces.Energy.blockNormalizedEnergy ν s (J z) (w ω).grad ≤ Y ω := by
    obtain ⟨Y, hYm, hy, hY⟩ := HD γ hγ (hsmall.trans hγ₀D) P hP ν m m k hk₃
      (fun ω x => κ ω x) G hfield hκ e z he₁ hz
    refine ⟨Y, hYm, hy.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), ?_⟩
    filter_upwards [hw₁, hY] with ω hω hYω
    simpa only [(Fixed.fixed_cutoff_reference_eq hP m ν).1] using hYω (w ω) hω
  have hlocal_ut (z : Vec d) (hz : (openCube z ((3 : ℝ) ^ m) ∩ W).Nonempty) :
      ∃ Y : ShellSequence d → ℝ, AEStronglyMeasurable Y P.toMeasure ∧
        eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B ∧
        ∀ᵐ ω ∂P.toMeasure, Interfaces.Energy.blockNormalizedEnergy ν s (J z) (ut ω).grad ≤ Y ω := by
    obtain ⟨Y, hYm, hy, hY⟩ := HS γ hγ (hsmall.trans hγ₀S) P hP ν m (m + 2) (by omega) z e' he'
    refine ⟨Y, hYm, hy.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)), ?_⟩
    have hJ : J z ⊆ Q :=
      (dirichlet_openCube_mono z (by omega : m + 2 ≤ m + k + 1)).trans
        (dirichlet_patch_top_subset hk₃ hz)
    have hJopen := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))).isOpen
    filter_upwards [hu', hut, hY] with ω hω htω hYω
    exact (hYω ((u' ω).restrict hJopen hJ) ((ut ω).restrict hJopen hJ) hω.2.1 htω.2.1).2
  have hrw := hweak.and (hut.mono fun _ h => h.1)
  have htww := hweakt.and (hw₁.mono fun _ h => h.2)
  obtain ⟨hr, hrE⟩ := HE γ hγ (hsmall.trans hγ₀E) P hP ν m k hk₃ false
    (fun ω => w ω - u ω) ut (fun ω => V ω - X ω) Xt
    (hVm.sub hXm).aemeasurable hXtm.aemeasurable hVX hXut
    (by
      filter_upwards [hrw] with ω ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      change IsDivFormWeakSolutionOn (fun x => (A ω x).transpose) Q (ut ω) 0
      rwa [htranspose ω])
    hlocal_ut t ht.le hξ ψ hψ
  obtain ⟨htf, htE⟩ := HE γ hγ (hsmall.trans hγ₀E) P hP ν m k hk₃ true
    (fun ω => wt ω - ut ω) w (fun ω => Vt ω - Xt ω) V
    (hVtm.sub hXtm).aemeasurable hVm.aemeasurable hVXt hVw
    (by
      filter_upwards [htww] with ω ⟨h₁, h₂⟩
      refine ⟨?_, h₂⟩
      change IsDivFormWeakSolutionOn (fun x => (A ω x).transpose) Q (wt ω - ut ω) 0
      rwa [htranspose ω])
    hlocal_w t ht.le hξt ψ hψ
  have hs₀ := dirichlet_stationary_pairing_average hP ν m (m + k) e e' he he' hCψ.le hψ
  let g (ω) := ν.1 * volumeAverage U (fun x => ψ x * vecDot ((u ω).grad x) ((ut ω).grad x))
  have hg : g =ᵐ[P.toMeasure] fun ω => ν.1 * volumeAverage U
      (fun x => ψ x * vecDot (e + (shellRealization F ω x).toVec) (e' + (shellRealization H ω x).toVec)) := by
    filter_upwards [hu, hut] with ω huω hutω
    dsimp only [g]
    rw [huω.2.1, hutω.2.1]
  have hIg : Integrable g P.toMeasure := hs₀.1.congr hg.symm
  have hMean : (∫ ω, g ω ∂P.toMeasure) = (3 : ℝ) ^ (-(d : ℤ)) * vecDot e e' * ν.1 * σderiv :=
    (integral_congr_ae hg).trans hs₀.2
  have hUQ : U ⊆ Q := dirichlet_openCube_mono 0 (by omega)
  obtain ⟨hi, hI⟩ := dirichlet_pairing_difference hUQ ν.1 ψ hψ.1.continuous.measurable
    (fun x => (dirichlet_bump_pointwise hCψ.le hψ x).1) w wt u ut hIg hr htf
  refine ⟨hi, ?_⟩
  change ENNReal.ofReal |(∫ ω, f ω ∂P.toMeasure) - (∫ ω, g ω ∂P.toMeasure)| ≤ _ at hI
  refine (hMean ▸ hI).trans ((add_le_add hrE htE).trans_eq ?_)
  have hnonneg : 0 ≤ C_E * t * s :=
    mul_nonneg (mul_nonneg hC_E.le ht.le) (effectiveDiffusivity P hP m ν).2.le
  rw [← add_mul, ← ENNReal.ofReal_add hnonneg hnonneg]
  congr 2
  dsimp only [C₄, t]
  ring

end SpontaneousStochasticity.Dirmean
