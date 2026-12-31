module

public import SpontaneousStochasticity.Omit.CenteredFlux
public import SpontaneousStochasticity.Omit.ResponseFlux
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeNullLagrangian
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Algsuperdiff.Section3.Provider.Base.CGBoundSpecialization
import SpontaneousStochasticity.Blocks.FieldSymmetry

/-! # The pointwise omission-box residual estimate -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Blocks Grad

/-- On the regular event, an original neutral harmonic function satisfies
the response estimate for the centered flux residual. The scalar in the
energy, the inverse ellipticity, and the flux residual is the same cutoff
diffusivity. The estimate is the deterministic part of
sections/05-contraction.tex:199–211. -/
theorem exists_omission_centered_flux_bound (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
      ∀ {gamma : ℝ} (hg : 0 < gamma) (M : ABKModel d) (m h h₀ : ℤ)
        (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (j : OmegaReg d gamma)
        (Q : Homogenization.TriadicCube d) (u : H1Function (openCubeSet Q)),
        let ν := M.nu
        let aNeutral := fun x => ν • (1 : Mat d) +
          retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j.1 x
        IsAHarmonicGradient aNeutral (openCubeSet Q) u.grad →
        let ω := Gauge.cutoffSampleOfOmegaReg hg j
        let σ := Annealed.sigmaBar M m
        let a := omissionCenteredCoeffOn ⟨ν, M.nu_pos⟩ m h h₀ j.1 Q
        let f := shellIncrement ω.1 (m + h₀) (m + h)
        let L := σ.1 * (lambdaSq Q (1 / 4) (.finite 2)
          (coefficientCutoffTriadicCoeffFamily M m ω))⁻¹
        let E := HomogenizationErrorOnCube Q (1 / 4) (.finite 2) (.finite 2)
          (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ.1)
        let H := blockDerivativeSize Q.scale (cubeBasePoint Q) (ShellField.scale σ.1⁻¹ f)
        let U := cubeDomain Q
        let r := averageVec U (fun x => matVecMul (a.toCoeffField x) (u.grad x)) -
          σ.1 • averageVec U u.grad
        let D := Real.sqrt (σ.1⁻¹ * average U (fun x => ν * vecNormSq (u.grad x)))
        σ.1⁻¹ * vecNorm r ≤ D * Real.sqrt (2 * (C * (1 + H * L) * (E ^ 2 + (1 + L) ^ 2 * H ^ 2))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hresp⟩ := omission_centered_tile_response d hd
  refine ⟨C, hC, ?_⟩
  intro gamma hg M m h h₀ hh₀ hh j Q u ν aNeutral hu ω σ a f L E H U r D
  let k := retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j.1
  let b := finiteShellIncrement j.1 (m + h₀) (m + h) (cubeBasePoint Q)
  have hb : b.transpose = -b := finiteShellIncrement_skew j.1 _ _ _
  have hflux : MemVectorL2 (openCubeSet Q) (fun x => matVecMul (aNeutral x) (u.grad x)) := by
    obtain ⟨lam, upper, _, _, hEll⟩ :=
      skewRegCoeff_locallyUniformlyElliptic ν M.nu_pos k (retainedShellSum_skew _ _ _ _) Q
    exact hEll.memVectorL2_matVecMul u.grad_memVectorL2
  have ha (x : Vec d) : a.toCoeffField x = aNeutral x - b := by
    rw [omissionCenteredCoeffOn_apply hg ⟨ν, M.nu_pos⟩ m h h₀ hh₀ hh]
    change coefficientCutoff ν m ω x +
        (finiteShellIncrement j.1 (m + h₀) (m + h) x - b) = aNeutral x - b
    rw [← add_sub_assoc]
    congr 1
    change neutralBlockCoefficient hg ν m h h₀ j x = _
    exact neutralBlockCoefficient_eq_retained hg ν m h h₀ hh₀ hh j x
  have hfun : a.toCoeffField = fun x => aNeutral x - b := funext ha
  have hcenter : IsAHarmonicGradient a.toCoeffField (openCubeSet Q) u.grad := by
    let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    rw [hfun]
    exact isAHarmonicGradient_sub_const_skew (isOpen_openCubeSet Q) hb hflux hu
  let sol : Solution U a := ⟨u, hcenter⟩
  have hbound :
      ∀ e : Vec d, vecNorm e = 1 →
        responseJ U a ((Real.sqrt σ.1)⁻¹ • e) (Real.sqrt σ.1 • e) ≤
          C * (1 + H * L) * (E ^ 2 + (1 + L) ^ 2 * H ^ 2) := by
    intro e he
    rw [omission_centered_response_pullback hg M m h h₀ hh₀ hh j Q]
    exact hresp M Q m h h₀ ω e he
  have hen : variationEnergyValue U a sol = average U (fun x => ν * vecNormSq (u.grad x)) := by
    unfold variationEnergyValue
    congr 1
    funext x
    have hk (y : Vec d) : matTranspose (k y - b) = -(k y - b) := by
      change (k y - b).transpose = _
      rw [Matrix.transpose_sub, retainedShellSum_skew, hb]
      abel
    have ha' : a.toCoeffField x = ν • (1 : Mat d) + (k x - b) := by
      rw [ha, ← add_sub_assoc]
    have hs := DivergenceFormProcess.Decay.symmPart_scalar_add_skew ha' (hk x)
    change vecDot (u.grad x) (matVecMul (symmPart (a.toCoeffField x)) (u.grad x)) = _
    rw [hs, Provider.Base.vecDot_matVecMul_smul_one]
  have h := omission_flux_defect_le_response U a sol σ.1 _ σ.2 hbound
  dsimp only at h
  rw [hen] at h
  exact h

end SpontaneousStochasticity.Omit
