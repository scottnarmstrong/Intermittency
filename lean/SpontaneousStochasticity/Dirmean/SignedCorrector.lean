module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.CorrectorMoment
import SpontaneousStochasticity.Dirmean.GradientMeasurability
import SpontaneousStochasticity.Dirmean.StationaryPairing
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Dirmean.MeanData
import SpontaneousStochasticity.Fixed.FieldScalars
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The two signed corrector energies on the inner Dirichlet cube -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Diffstat Interfaces.Dirmean Interfaces.Fixed
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)
open scoped ENNReal

/-- The matching signed differences are harmonic. Their normalized
interior energies are square integrable and their L² norms satisfy the
fixed-cutoff decay (sections/05-contraction.tex:434–441). -/
theorem exists_dirichlet_signed_corrector_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ α C γ₀ : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (m k : ℤ), 0 ≤ k →
      let n := m + k + 2
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let I := openCube (0 : Vec d) ((3 : ℝ) ^ (n - 1))
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let κ := fun (ω : ShellSequence d) x => Blocks.retainedShellSum m ∅ ∅ ω x
      let A := fun ω x => ν.1 • (1 : Mat d) + κ ω x
      let At := fun ω x => (A ω x).transpose
      let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
      ∀ e e' : Vec d, vecNormSq e = 1 → vecNormSq e' = 1 →
      let F := stationaryCorrection hP hκ ν e
      let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
      ∀ w wt u ut : ShellSequence d → H1Function Q,
        (∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (A ω) e (w ω) ∧
          isDirichletCellPotential Q (At ω) e' (wt ω) ∧
          IsDivFormWeakSolutionOn (A ω) Q (u ω) 0 ∧ IsDivFormWeakSolutionOn (At ω) Q (ut ω) 0 ∧
          (u ω).grad = (fun x => e + (shellRealization F ω x).toVec) ∧
          (ut ω).grad = (fun x => e' + (shellRealization H ω x).toVec) ∧
          isFixedCutoffCorrector F ω (fun x => (u ω).toFun x - vecDot e x) ∧
          isFixedCutoffCorrector H ω (fun x => (ut ω).toFun x - vecDot e' x)) →
        let D := fun ω => Interfaces.Energy.blockNormalizedEnergy ν s I (w ω - u ω).grad
        let Dt := fun ω => Interfaces.Energy.blockNormalizedEnergy ν s I (wt ω - ut ω).grad
        let B := ENNReal.ofReal (C * (3 : ℝ) ^ (-α * (k : ℝ)))
        (∀ᵐ ω ∂P.toMeasure, IsDivFormWeakSolutionOn (A ω) Q (w ω - u ω) 0 ∧
          IsDivFormWeakSolutionOn (At ω) Q (wt ω - ut ω) 0) ∧
        MemLp D 2 P.toMeasure ∧ MemLp Dt 2 P.toMeasure ∧
        eLpNorm D 2 P.toMeasure ≤ B ∧ eLpNorm Dt 2 P.toMeasure ≤ B ∧
        eLpNorm D 2 P.toMeasure + eLpNorm Dt 2 P.toMeasure ≤
          ENNReal.ofReal (2 * C * (3 : ℝ) ^ (-α * (k : ℝ))) := by
  obtain ⟨α, C, γ₀, hα, hα', hC, hγ₀, hγ₀', Hξ⟩ := dirichlet_corrector_energy d cstar hcstar
  refine ⟨α, C, γ₀, hα, hα', hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall P hP ν m k hk n Q I s κ A At hκ e e' he he' F H w wt u ut hsol D Dt B
  let G : {M : MeasurableSpace (ShellSequence d) // M ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel (d := d) (Set.Iic m)⟩
  let κt (ω : ShellSequence d) (x : Vec d) := -κ ω x
  let hκt := stationarySkewField_neg hκ
  obtain ⟨hfield, hfieldt, hAm, hAtm, hAt⟩ := dirichlet_pure_cutoff_data hP ν m
  have hAt₀ : At = fun ω x => ν.1 • (1 : Mat d) + κt ω x := hAt
  have hm_n : m ≤ n := by dsimp only [n]; omega
  have hdec : C * (3 : ℝ) ^ (-α * ((n - m : ℤ) : ℝ)) ≤ C * (3 : ℝ) ^ (-α * (k : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (k : ℝ) ≤ ((n - m : ℤ) : ℝ) := by
      exact_mod_cast (show k ≤ n - m by dsimp only [n]; omega)
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hα.le)
  have hD : eLpNorm' D 2 P.toMeasure ≤ B := by
    have hh := Hξ γ hγ hsmall P hP ν m m n hm_n κ G hfield hκ e he w u
      (hsol.mono fun _ ⟨hw, _, hu, _, _, _, huc, _⟩ => ⟨hw, hu, huc⟩)
    change eLpNorm' (fun ω => Interfaces.Energy.blockNormalizedEnergy ν
      (shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)) I (w ω - u ω).grad)
      2 P.toMeasure ≤ _ at hh
    rw [show shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) = s from
      (Fixed.fixed_cutoff_reference_eq hP m ν).1] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal hdec)
  have hDt : eLpNorm' Dt 2 P.toMeasure ≤ B := by
    have hh := Hξ γ hγ hsmall P hP ν m m n hm_n κt G hfieldt hκt e' he' wt ut
      (hAt₀ ▸ (hsol.mono fun _ ⟨_, hw, _, hu, _, _, _, huc⟩ => ⟨hw, hu, huc⟩))
    change eLpNorm' (fun ω => Interfaces.Energy.blockNormalizedEnergy ν
      (shellEffectiveConductivity (shellSkewCoeffLaw P ν hκt)) I (wt ω - ut ω).grad)
      2 P.toMeasure ≤ _ at hh
    rw [show shellEffectiveConductivity (shellSkewCoeffLaw P ν hκt) = s from
      (Fixed.fixed_cutoff_reference_eq hP m ν).2] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal hdec)
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn I) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (n - 1))).isFiniteMeasure_restrict_volume
  obtain ⟨X, hXm, hXe⟩ := exists_dirichlet_stationary_gradient_class hP Q e F
  obtain ⟨Xt, hXtm, hXte⟩ := exists_dirichlet_stationary_gradient_class hP Q e' H
  have hXu : ∀ᵐ ω ∂P.toMeasure, (X ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (u ω).grad := by
    filter_upwards [hXe, hsol] with ω hx hω
    exact hω.2.2.2.2.1.symm ▸ hx
  have hXut : ∀ᵐ ω ∂P.toMeasure, (Xt ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (ut ω).grad := by
    filter_upwards [hXte, hsol] with ω hx hω
    exact hω.2.2.2.2.2.1.symm ▸ hx
  obtain ⟨V, hVm, _, hVX, hweak⟩ := dirichlet_difference_data hκ ν n e he w u hAm
    (hsol.mono fun _ h => ⟨h.1, h.2.2.1⟩) X hXu
  obtain ⟨Vt, hVtm, _, hVXt, hweakt⟩ := dirichlet_difference_data hκt ν n e' he' wt ut (hAt₀ ▸ hAtm)
    (hAt₀ ▸ (hsol.mono fun _ h => ⟨h.2.1, h.2.2.2.1⟩)) Xt hXut
  have hIQ : I ⊆ Q := dirichlet_openCube_mono 0 (by omega)
  have hmD : AEStronglyMeasurable D P.toMeasure :=
    (ae_dirichlet_energy_measurable hIQ (hVm.sub hXm).aemeasurable hVX ν s).aestronglyMeasurable
  have hmDt : AEStronglyMeasurable Dt P.toMeasure :=
    (ae_dirichlet_energy_measurable hIQ (hVtm.sub hXtm).aemeasurable hVXt ν s).aestronglyMeasurable
  have h₂ {T : ShellSequence d → ℝ} (hm : AEStronglyMeasurable T P.toMeasure)
      (hT : eLpNorm' T 2 P.toMeasure ≤ B) :
      MemLp T 2 P.toMeasure ∧ eLpNorm T 2 P.toMeasure ≤ B := by
    have hh : eLpNorm T 2 P.toMeasure ≤ B := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm, ENNReal.toReal_ofNat]
      exact hT
    exact ⟨hh.trans_lt ENNReal.ofReal_lt_top, hh⟩
  obtain ⟨hDm, hD₂⟩ := h₂ hmD hD
  obtain ⟨hDtm, hDt₂⟩ := h₂ hmDt hDt
  refine ⟨hweak.and (hAt₀.symm ▸ hweakt), hDm, hDtm, hD₂, hDt₂, (add_le_add hD₂ hDt₂).trans_eq ?_⟩
  dsimp only [B]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SpontaneousStochasticity.Dirmean
