module

public import SpontaneousStochasticity.Localexit.CutoffLimit
public import SpontaneousStochasticity.Localexit.NewtonLoad
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section5.Support.RepresentativeComparator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Pointwise comparison for the killed zero-discount occupation -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory MarkovProcess
open DivergenceFormProcess.Form
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.Section5.Field
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Viscous
open scoped ENNReal BoundedContinuousFunction

variable {d : ℕ}

private theorem localexit_comparator (hd : 2 ≤ d) (M : ABKModel d) (y : Vec d)
    (g : Vec d → Vec d) {K : ℝ} (hK : 0 ≤ K) :
    holderSeminormOn (openCube y 1) (1 / 2) g ≤ ENNReal.ofReal K →
    ∃ (v : H10Function (openCube y 1)) (vRep : Vec d → ℝ), Continuous vRep ∧
      vRep =ᵐ[volume.restrict (openCube y 1)] v.toH1Function.toFun ∧
      IsDivFormWeakSolutionOn (fun _ => (Annealed.sigmaBar M 0 : ℝ) • (1 : Mat d))
        (openCube y 1) v.toH1Function g := by
  have hcube : cubeSetAt y 0 = openCube y 1 := by
    simpa only [zpow_zero] using Gridholder.gridholder_cubeSetAt_eq_openCube y 0
  rw [← hcube]
  intro hg
  obtain ⟨_, _, hcomp⟩ := exists_lipschitzRepresentative_comparator d hd
  obtain ⟨v, vRep, _, _, hv, _, _, _, _, _, hEq, hLip, _, _⟩ :=
    hcomp M 0 y g K ((holderSeminormOn_le_ofReal_iff hK).mp hg)
  obtain ⟨w, hwf, hwg⟩ := hv.1
  refine ⟨w, vRep, hLip.continuous, ?_, ?_⟩
  · exact hEq.symm.trans (Filter.Eventually.of_forall hwf)
  · intro phi
    have hh := hv.2 phi
    simpa only [hwg] using hh

private theorem localexit_scaledComparator {Q : Set (Vec d)} (v : H10Function Q)
    {s : ℝ} {F : Vec d → ℝ} {g : Vec d → Vec d} (hF : MemScalarL2 Q F)
    (hv : IsDivFormWeakSolutionOn (fun _ => s • (1 : Mat d)) Q v.toH1Function g)
    (hdiv : ∀ φ : H10Function Q,
      (∫ x in Q, F x * φ.toH1Function.toFun x) =
        -(∫ x in Q, vecDot (g x) (φ.toH1Function.grad x))) :
    IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) Q F (s • v).toH1Function := by
  refine ⟨hF, fun phi => ?_⟩
  have he (x : Vec d) : (s • v).toH1Function.grad x = s • v.toH1Function.grad x := rfl
  simpa only [he, matVecMul_one, smul_matVecMul] using (hv phi).trans (hdiv phi).symm

/-- On one comparison event, every bounded continuous unit-norm load and every
interior start obeys the zero-discount occupation comparison. -/
theorem localexit_occupationComparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (hd : 2 ≤ d) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma₀ a₀ C : ℝ, 0 < gamma₀ ∧ 0 < a₀ ∧ 0 < C ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P),
        ∀ (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma₀ →
        ∀ (nu : {v : ℝ // 0 < v}) (eps : ℝ), eps ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        ∀ (omega : FullSample d gamma) (hreg : omega.1.1 ∈ OmegaReg d gamma)
          (L : Vec d → PathLaw d), IsViscousPathFamily hg ⟨omega.1.1, hreg⟩ nu L →
          ∀ y : Vec d, omega.1.1 ∈ localexitComparisonEvent hP nu Creg a₀ y eps →
            ∀ f : openCube y 1 →ᵇ ℝ, ‖f‖ ≤ 1 →
            ∃ (w : H10Function (openCube y 1)) (wRep : Vec d → ℝ),
              Continuous wRep ∧
              wRep =ᵐ[volume.restrict (openCube y 1)] w.toH1Function.toFun ∧
              IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube y 1)
                (extendCubeDatum (openCube y 1) f) w.toH1Function ∧
              ∀ x ∈ openCube y 1,
                |(effectiveDiffusivity P hP 0 nu : ℝ) *
                  (∫ path, cubeOccupation (openCube y 1) 0 f path ∂(L x).toMeasure) -
                    wRep x| ≤ C * eps := by
  obtain ⟨gamma₀, Ci, hgamma₀, hCi, hcomp⟩ :=
    localexit_fullStreamComparison d cstar hcstar Creg hCreg
  obtain ⟨Cn, hCn, hnewt⟩ := localexit_newtonLift d hd
  refine ⟨gamma₀, Ci⁻¹, Ci * Cn, hgamma₀, inv_pos.mpr hCi, mul_pos hCi hCn, ?_⟩
  intro gamma P hP hg hgamma nu eps hep omega hreg L hL y hevent f hf
  let Q := openCube y 1
  let F := extendCubeDatum Q f
  let M := cutoffABKModel P hP nu
  let s := (effectiveDiffusivity P hP 0 nu : ℝ)
  let : NeZero d := ⟨by omega⟩
  let : IsFiniteMeasure (volume.restrict Q) := (viscousCube_domain y 1).isFiniteMeasure_restrict_volume
  have hb (x : Vec d) : ‖F x‖ ≤ ‖f‖ :=
    (Real.norm_eq_abs _).trans_le (abs_extendCubeDatum_le_norm y 1 f x)
  have hF : MemLp F ∞ (volume.restrict Q) :=
    memLp_top_of_bound (measurable_extendCubeDatum y 1 f).aestronglyMeasurable _ (ae_of_all _ hb)
  have hle : lpNorm F ∞ (volume.restrict Q) ≤ 1 := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => (hb x).trans hf))
  obtain ⟨g, hgL, hgK, hdiv⟩ := hnewt y F hF
  have hgK' := hgK.trans (ENNReal.ofReal_le_ofReal
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hCn.le))
  obtain ⟨v, vRep, hvC, hvEq, hv⟩ := localexit_comparator hd M y g hCn.le hgK'
  let uRep := viscousCubeRep hg ⟨omega.1.1, hreg⟩ nu hd y zero_lt_one 0 le_rfl F
    (measurable_extendCubeDatum y 1 f) (abs_extendCubeDatum_le_norm y 1 f)
  obtain ⟨_, u, huEq, hu⟩ := viscousCubeRep_spec hg ⟨omega.1.1, hreg⟩ nu hd y zero_lt_one
    0 le_rfl F (measurable_extendCubeDatum y 1 f) (abs_extendCubeDatum_le_norm y 1 f)
  have hu' : IsDivFormWeakSolutionOn
      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg ⟨omega.1.1, hreg⟩ x)
      Q u.toH1Function g := by
    intro phi
    have hh := hu.2 phi
    simp only [zero_mul, sub_zero, viscousAnalyticData_a] at hh
    exact hh.trans (hdiv phi)
  have hcube : cubeSetAt y 0 = Q := by
    simpa only [Q, zpow_zero] using Gridholder.gridholder_cubeSetAt_eq_openCube y 0
  have hpoint := hcomp hP hg hgamma nu eps hep omega hreg y g Cn hCn.le hevent
  rw [hcube] at hpoint
  have hpoint' := hpoint hgK' hgL u v hu' hv uRep vRep uRep.continuous.continuousOn
    hvC.continuousOn huEq.symm hvEq
  have hs : 0 < s := (effectiveDiffusivity P hP 0 nu).2
  refine ⟨s • v, fun x => s * vRep x, continuous_const.mul hvC, ?_,
    localexit_scaledComparator v (hF.mono_exponent le_top) hv hdiv, ?_⟩
  · filter_upwards [hvEq] with x hx
    change s * vRep x = s * v.toH1Function.toFun x
    rw [hx]
  · intro x hx
    have he := viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL y zero_lt_one
      0 le_rfl f hx
    change uRep x = _ at he
    rw [← he, ← mul_sub, abs_mul, abs_of_nonneg hs.le]
    calc
      _ ≤ s * (Ci * eps * Cn / s) := mul_le_mul_of_nonneg_left (hpoint' x hx) hs.le
      _ = _ := by field_simp

end SpontaneousStochasticity.Localexit
