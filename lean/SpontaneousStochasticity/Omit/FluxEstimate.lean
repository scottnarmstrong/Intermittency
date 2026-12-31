module

public import SpontaneousStochasticity.Omit.CenteredResidual
public import SpontaneousStochasticity.Omit.CutoffGauges
import SpontaneousStochasticity.Omit.FluxMoments
import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Algsuperdiff.Section4.Support.ErrorSwitch
import Algsuperdiff.Section3.Provider.Corrector.DirichletLowerBound

/-! # The order-eight bound of the stationary centered flux -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section4.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open CoarseObservables Blocks Grad Diffstat Interfaces.Energy
open scoped ENNReal

private theorem omission_response_energy_eq {d : ℕ} (Q : Homogenization.TriadicCube d)
    {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 ≤ σ) (f : Vec d → Vec d) :
    Real.sqrt (σ⁻¹ * Book.Ch02.average (cubeDomain Q) (fun x => ν * vecNormSq (f x))) =
      blockNormalizedEnergy ν σ (openCubeSet Q) f := by
  unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On
  simp_rw [Algsuperdiff.Section3.Provider.Corrector.norm_sq_ofVec]
  have hw : ((cubeDomain Q : Domain d) : Set (Vec d)) = openCubeSet Q := cubeDomain_coe Q
  unfold Book.Ch02.average volumeAverage
  rw [hw, integral_const_mul, ← Real.sqrt_mul (div_nonneg hν hσ)]
  congr 1
  rw [div_eq_mul_inv]
  simp only [vecNormSq]
  ring

/-- The order-eight flux estimate from sections/05-contraction.tex:226,
on the stationary carrier. The four input moment bounds refer to the
upper-band derivative, the base inverse ellipticity, the base defect
and the neutral energy on the same origin box. -/
theorem exists_omission_stationary_residual_moment (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
      ∀ {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
        (hg : 0 < gamma) (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ)
        (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (e : Vec d) {ρ : ℝ}
        (hκ : IsStationarySkewField P (fun ω x =>
          retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ)
        (J : ShellGradientL2 P),
        let F := stationaryCorrection hP hκ ν e
        (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
          shellSkewFlux ν (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x)
            (fun ω => HilbertVec.ofVec e + F ω) →
        let M := cutoffABKModel P hP ν
        let μ := (cutoffSampleLaw M).toMeasure
        let σ := (effectiveDiffusivity P hP m ν : ℝ)
        let Q := originCube d n
        let H := fun ω => blockDerivativeSize n 0 (normalizedUpperBlock P hP ν m h h₀ ω)
        let L := fun ω : CutoffSample d => σ *
          (lambdaSq Q (1 / 4) (.finite 2) (coefficientCutoffTriadicCoeffFamily M m ω))⁻¹
        let E := fun ω : CutoffSample d =>
          HomogenizationErrorOnCube Q (1 / 4) (.finite 2) (.finite 2)
            (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ)
        let D := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n))
          (blockGradientRealization e F ω)
        ∀ {δ A : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ A →
          eLpNorm H 32 P.toMeasure ≤ ENNReal.ofReal (A * δ) →
          eLpNorm L 32 μ ≤ ENNReal.ofReal A →
          eLpNorm E 32 μ ≤ ENNReal.ofReal (A * δ) →
          eLpNorm D 32 P.toMeasure ≤ ENNReal.ofReal A →
          let R := omissionBoxResidual hP ν m h h₀ n e F J
          MemLp R 8 P.toMeasure ∧
            eLpNorm R 8 P.toMeasure ≤ ENNReal.ofReal (C * (1 + 4 * A) ^ 4 * δ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hresp⟩ := exists_omission_centered_flux_bound d hd
  refine ⟨Real.sqrt (20 * C), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro gamma cstar P hP hg ν m h h₀ n hh₀ hh e ρ hκ J F hJ M μ σ Q H L E D δ A hδ hδ₁ hA hH hL hE hD R
  let T : CutoffSample d → ShellSequence d := Subtype.val
  obtain ⟨hmp, hreg⟩ := omission_cutoff_sample_projection hP ν
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hz : cubeBasePoint Q = 0 := by
    funext i
    change ((0 : ℤ) : ℝ) * (3 : ℝ) ^ n = 0
    simp
  have hU : openCubeSet Q = openCube (0 : Vec d) ((3 : ℝ) ^ n) := by
    rw [Composite.composite_openCubeSet_eq, hz]
    rfl
  have hB : Measurable (fun ω => normalizedUpperBlock P hP ν m h h₀ ω 0) := by
    unfold normalizedUpperBlock
    exact ((measurable_pi_apply (0 : Vec d)).comp (finiteShellIncrement_measurable_realization _ _)).const_smul σ⁻¹
  have hK := stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) hB
  have hR : StronglyMeasurable R := by
    unfold R omissionBoxResidual
    have hg' := (stronglyMeasurable_const (b := HilbertVec.ofVec e)).add
      (Lp.stronglyMeasurable (omissionBoxAverage hP n F))
    have happ : Continuous (fun t : (HilbertVec d →L[ℝ] HilbertVec d) × HilbertVec d => t.1 t.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (((Lp.stronglyMeasurable (omissionBoxAverage hP n J)).const_smul σ⁻¹).sub
      (happ.comp_stronglyMeasurable (hK.prodMk hg'))).sub hg' 
  have hHm : MemLp H 32 P.toMeasure := hH.trans_lt ENNReal.ofReal_lt_top
  have hDm : MemLp D 32 P.toMeasure := hD.trans_lt ENNReal.ofReal_lt_top
  have hH' : eLpNorm (H ∘ T) 32 μ ≤ ENNReal.ofReal (A * δ) := by
    rw [eLpNorm_comp_measurePreserving
      hHm.aestronglyMeasurable hmp]
    exact hH
  have hD' : eLpNorm (D ∘ T) 32 μ ≤ ENNReal.ofReal A := by
    rw [eLpNorm_comp_measurePreserving
      hDm.aestronglyMeasurable hmp]
    exact hD
  have hupper (ω : CutoffSample d) : normalizedUpperBlock P hP ν m h h₀ ω.1 =
      (ShellField.scale σ⁻¹ (shellIncrement ω.1 (m + h₀) (m + h)) : Vec d → Mat d) := by
    funext x
    simp only [normalizedUpperBlock, ShellField.scale_apply]
    rw [shellIncrement_apply_eq_cutoff_sub ω (by omega), cutoff_sub_cutoff_eq_finiteShellIncrement ω (by omega)]
  have hnon : ∀ᵐ ω ∂μ, 0 ≤ H (T ω) ∧ 0 ≤ L ω ∧ 0 ≤ E ω ∧ 0 ≤ D (T ω) := by
    refine ae_of_all _ fun ω => ?_
    refine ⟨?_, ?_, homogenizationErrorOnCube_two_two_nonneg' Q (by norm_num) _ _, ?_⟩
    · change 0 ≤ blockDerivativeSize n 0 (normalizedUpperBlock P hP ν m h h₀ ω.1)
      rw [hupper ω, ← hz]
      exact Composite.composite_blockDerivativeSize_nonneg Q _
    · exact mul_nonneg hσ.le (inv_nonneg.mpr (lambdaSq_nonneg _ _ (by norm_num) (by norm_num)))
    · exact mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have he := omissionBoxResidual_toVec_ae hP hg ν m h h₀ n hh₀ hh e hκ J hJ
  have hpoint : ∀ᵐ ω ∂μ, ‖(R ∘ T) ω‖ ≤ (D ∘ T) ω * Real.sqrt
      (2 * (C * (1 + (H ∘ T) ω * L ω) * (E ω ^ 2 + (1 + L ω) ^ 2 * (H ∘ T) ω ^ 2))) := by
    filter_upwards [hreg, hmp.quasiMeasurePreserving.ae he] with ω hω hbox
    obtain ⟨u, hu, hHarm, hres⟩ := hbox
    let j : OmegaReg d gamma := ⟨ω.1, hω⟩
    have hj : Gauge.cutoffSampleOfOmegaReg hg j = ω := Subtype.ext rfl
    have hb := hresp hg M m h h₀ hh₀ hh j Q u hHarm
    dsimp only at hb
    rw [hj] at hb
    change (R (T ω)).toVec = _ at hres
    have hnorm (v : Vec d) : ‖HilbertVec.ofVec v‖ = vecNorm v := by
      apply (sq_eq_sq₀ (norm_nonneg _) (vecNorm_nonneg _)).mp
      rw [vecNorm_sq_eq_vecNormSq]
      exact Algsuperdiff.Section3.Provider.Corrector.norm_sq_ofVec v
    have hrnorm : ‖(R ∘ T) ω‖ = σ⁻¹ * vecNorm
        (averageVec (cubeDomain Q) (fun x => matVecMul
          ((omissionCenteredCoeffOn ν m h h₀ ω.1 Q).toCoeffField x) (u.grad x)) -
            σ • averageVec (cubeDomain Q) u.grad) := by
      change ‖R (T ω)‖ = _
      rw [← HilbertVec.ofVec_toVec (R (T ω)), hres,
        show ∀ v : Vec d, HilbertVec.ofVec (σ⁻¹ • v) = σ⁻¹ • HilbertVec.ofVec v from
          (HilbertVec.ofVecL d).map_smul σ⁻¹, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), hnorm]
    rw [hrnorm]
    change _ ≤ (D ∘ T) ω * Real.sqrt _
    have hDphys : (D ∘ T) ω = Real.sqrt
        (σ⁻¹ * Book.Ch02.average (cubeDomain Q) (fun x => ν.1 * vecNormSq (u.grad x))) := by
      rw [omission_response_energy_eq Q ν.2.le hσ.le]
      change u.grad = blockGradientRealization e F ω.1 at hu
      rw [hu]
      exact congrArg (fun U => blockNormalizedEnergy ν σ U (blockGradientRealization e F ω.1)) hU.symm
    rw [hDphys]
    change _ ≤ _ * Real.sqrt (2 * (C * (1 + H ω.1 * L ω) *
      (E ω ^ 2 + (1 + L ω) ^ 2 * H ω.1 ^ 2)))
    have hhphys : H ω.1 =
      blockDerivativeSize Q.scale (cubeBasePoint Q)
        (ShellField.scale σ⁻¹ (shellIncrement ω.1 (m + h₀) (m + h))) := by
      change blockDerivativeSize n 0 (normalizedUpperBlock P hP ν m h h₀ ω.1) = _
      rw [hupper ω, hz]
      rfl
    rw [hhphys]
    exact hb
  have h := omission_centered_flux_moment
    ((hR.comp_measurable hmp.measurable).aestronglyMeasurable) hC.le hδ hδ₁ hA hnon hH' hL hE hD' hpoint
  rw [memLp_iff, eLpNorm_comp_measurePreserving hR.aestronglyMeasurable hmp] at h
  exact h

end SpontaneousStochasticity.Omit
