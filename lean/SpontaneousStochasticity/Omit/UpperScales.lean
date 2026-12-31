module

public import SpontaneousStochasticity.Omit.InductionEnvelope
public import SpontaneousStochasticity.Interfaces.Omit
import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import SpontaneousStochasticity.Composite.CutoffDefectMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Homogenization.CoarseGraining.OriginCubeOpenBridge
import SpontaneousStochasticity.Gridholder.ABK

/-! # The translated upper-scale response at tolerance ε² -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02
open Homogenization.IndependentSums Interfaces.Omit MeasureTheory
open scoped ENNReal

/-- The upper half of the box depths satisfies the ABK separation requirement
of `sections/05-contraction.tex:218–220`, including the integer half-width. -/
theorem omission_upper_scale_separation (Chom eps : ℝ) (m ell : ℤ)
    (hell : m + omissionFirstWidth Chom eps / 2 ≤ ell) :
    (m : ℝ) ≤ (ell : ℝ) - Chom * |Real.log (eps ^ 2)| := by
  let t := Chom * |Real.log (eps ^ 2)|
  let w := omissionFirstWidth Chom eps
  have hw : ⌈2 * t⌉ + 4 ≤ w := by
    have ht : 2 * t = 2 * Chom * |Real.log (eps ^ 2)| := by
      dsimp [t]
      ring
    rw [ht]
    exact add_le_add (le_max_left _ _) le_rfl
  have hdiv : w ≤ 2 * (w / 2) + 1 := by omega
  have hceil : 2 * t ≤ (⌈2 * t⌉ : ℤ) := Int.le_ceil _
  have hhalf : (w / 2 : ℤ) ≤ ell - m := by omega
  have hw' : ((⌈2 * t⌉ : ℤ) : ℝ) + 4 ≤ (w : ℝ) := by exact_mod_cast hw
  have hdiv' : (w : ℝ) ≤ 2 * ((w / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hdiv
  have hhalf' : ((w / 2 : ℤ) : ℝ) ≤ (ell : ℝ) - (m : ℝ) := by exact_mod_cast hhalf
  change (m : ℝ) ≤ (ell : ℝ) - t
  linarith only [hceil, hw', hdiv', hhalf']

private theorem omission_response_translate {d : ℕ} [NeZero d]
    (nu : ℝ) (m ell : ℤ) (z p q : Vec d) (omega : Cutoff.CutoffSample d) :
    ResponseJ (openCube z ((3 : ℝ) ^ ell)) p q (Cutoff.coefficientCutoff nu m omega).toFun =
      ResponseJ (cubeSet (originCube d ell)) p q
        (Cutoff.coefficientCutoff nu m (Cutoff.translateCutoffSample z omega)).toFun := by
  rw [← Gridholder.gridholder_cubeSetAt_eq_openCube,
    Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet,
    ResponseJ_translateSet_eq_translateCoeffField, ResponseJ_cubeSet_originCube_eq_openCubeSet,
    Cutoff.coefficientCutoff_translateCutoffSample]
  rfl

/-- The two ABK response envelopes at tolerance ε² for a translated box.
The same witnesses dominate the literal response for every unit direction
on a common event. The envelope parameter is chosen before the shell law,
viscosity, cutoff, cube scale and center. See
`sections/05-contraction.tex:218–224`. -/
theorem exists_omission_upper_scale_response (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ E : {E : ℝ // 1 ≤ E}, 15 * cstar⁻¹ ≤ (E : ℝ) ∧
      ∀ (Chom : ℝ), isOmissionHomogenizationConstant d Chom →
      ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ gamma : ℝ, gamma ≤ ((E : ℝ)⁻¹) ^ 10 →
        gamma ≤ Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * eps ^ 2 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (m ell : ℤ) (z : Vec d),
        m + omissionFirstWidth Chom eps / 2 ≤ ell →
        let M := CoarseObservables.cutoffABKModel P hP nu
        ∃ Y Z : Cutoff.CutoffSample d → ℝ,
          Measurable Y ∧ Measurable Z ∧
          IsBigOWith (Cutoff.cutoffSampleLaw M).toMeasure (gammaSigma 1) Y
            (eps ^ 2 * (E : ℝ) ^ 2 * gamma) ∧
          IsBigOWith (Cutoff.cutoffSampleLaw M).toMeasure (gammaSigma (1 / 4)) Z
            (eps ^ 2 * Real.exp (-(2 * ((E : ℝ)⁻¹) ^ 3 * gamma⁻¹))) ∧
          ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
            ∀ e : Vec d, vecNorm e = 1 →
              ResponseJ (openCube z ((3 : ℝ) ^ ell))
                (Observable.inverseSqrtLoad (effectiveDiffusivity P hP m nu) e)
                (Observable.sqrtLoad (effectiveDiffusivity P hP m nu) e)
                (Cutoff.coefficientCutoff nu.1 m omega).toFun ≤
                Y omega + Z omega := by
  obtain ⟨E, hE, hInduction⟩ := exists_omission_induction_envelope d cstar hcstar
  refine ⟨E, hE, ?_⟩
  intro Chom hChom eps heps gamma hgammaE hgammaHom P hP nu m ell z hell
  let M := CoarseObservables.cutoffABKModel P hP nu
  have hc : Disorder.cstar M = cstar := CoarseObservables.cutoffABKModel_cstar P hP nu
  have h := hChom.2 M ell E (by rw [hc]; exact hE) hgammaE
    (fun k _ => hInduction M hc hgammaE k) (eps ^ 2)
    (Provider.MultiscaleEstimate.sq_mem_Ioc_of_mem_Ioc heps) hgammaHom
  obtain ⟨Y, Z, _, _, _, _, _, hY, hZ, hdom, hYtail, hZtail⟩ :=
    Provider.MultiscaleEstimate.isCommonEventTwoTermBigOWith_comp_translateCutoffSample M z h
  have hmp : MeasurePreserving (Cutoff.translateCutoffSample z)
      (Cutoff.cutoffSampleLaw M).toMeasure (Cutoff.cutoffSampleLaw M).toMeasure :=
    ⟨Cutoff.measurable_translateCutoffSample z,
      Cutoff.map_translateCutoffSample_cutoffSampleLaw M z⟩
  refine ⟨Y, Z, hY, hZ, hYtail, hZtail, ?_⟩
  filter_upwards [hdom, hmp.quasiMeasurePreserving.ae
    (Observable.ae_forall_cutoffResponseJ_eq_literal M ell m)] with omega hupper hresponse
  intro e he
  rw [omission_response_translate]
  change ResponseJ (cubeSet (originCube d ell))
    (Observable.inverseSqrtLoad (Annealed.sigmaBar M m) e)
    (Observable.sqrtLoad (Annealed.sigmaBar M m) e)
    (Cutoff.coefficientCutoff M.nu m (Cutoff.translateCutoffSample z omega)).toFun ≤ _
  rw [← hresponse e]
  exact hupper ⟨(m, ⟨e, he⟩), omission_upper_scale_separation Chom eps m ell hell⟩

private theorem omission_upper_scale_rare_le {E gamma : ℝ} (hE : 0 < E) (hg : 0 < gamma) :
    Real.exp (-(2 * E⁻¹ ^ 3 * gamma⁻¹)) ≤ E ^ 3 / 2 * gamma := by
  let t := 2 * E⁻¹ ^ 3 * gamma⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hexp : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
  calc
    Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ t⁻¹ := inv_anti₀ ht hexp
    _ = _ := by dsimp [t]; field_simp

/-- The order-`p` upper-scale bound of `sections/05-contraction.tex:220–224`.
A single nonnegative measurable envelope bounds all unit responses for each
orientation and fixed translated tile. -/
theorem exists_omission_upper_scale_moment (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ E : {E : ℝ // 1 ≤ E}, 15 * cstar⁻¹ ≤ (E : ℝ) ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Chom : ℝ), isOmissionHomogenizationConstant d Chom →
      ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ gamma : ℝ, gamma ≤ ((E : ℝ)⁻¹) ^ 10 →
        gamma ≤ Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * eps ^ 2 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (m ell : ℤ) (z : Vec d),
        m + omissionFirstWidth Chom eps / 2 ≤ ell →
        let M := CoarseObservables.cutoffABKModel P hP nu
        let μ := (Cutoff.cutoffSampleLaw M).toMeasure
        ∀ adjoint : Bool, ∃ U : Cutoff.CutoffSample d → ℝ,
          Measurable U ∧ (∀ ω, 0 ≤ U ω) ∧ MemLp U (ENNReal.ofReal p) μ ∧
          eLpNorm U (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * eps ^ 2 * gamma) ∧
          ∀ᵐ omega ∂μ, ∀ e : Vec d, vecNorm e = 1 →
            ResponseJ (openCube z ((3 : ℝ) ^ ell))
              (Observable.inverseSqrtLoad (effectiveDiffusivity P hP m nu) e)
              (Observable.sqrtLoad (effectiveDiffusivity P hP m nu) e)
              (fun x => Interfaces.Compare.comparisonOrient adjoint
                (Cutoff.coefficientCutoff nu.1 m omega x)) ≤ U omega := by
  obtain ⟨E, hE, hUpper⟩ := exists_omission_upper_scale_response d cstar hcstar
  refine ⟨E, hE, ?_⟩
  intro p hp
  have hEp : 0 < (E : ℝ) := zero_lt_one.trans_le E.2
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let C₁ := gammaMomentConst 1 * p ^ (1 : ℝ)⁻¹
  let C₂ := gammaMomentConst (1 / 4) * p ^ ((1 / 4 : ℝ))⁻¹
  have hC₁ : 0 < C₁ := mul_pos (gammaMomentConst_pos zero_lt_one) (Real.rpow_pos_of_pos hp0 _)
  have hC₂ : 0 < C₂ := mul_pos (gammaMomentConst_pos (by norm_num)) (Real.rpow_pos_of_pos hp0 _)
  let C := C₁ * (E : ℝ) ^ 2 + C₂ * ((E : ℝ) ^ 3 / 2)
  have hC : 0 < C := add_pos (mul_pos hC₁ (pow_pos hEp _))
    (mul_pos hC₂ (half_pos (pow_pos hEp _)))
  refine ⟨C, hC, ?_⟩
  intro Chom hChom eps heps gamma hgammaE hgammaHom P hP nu m ell z hell
  let M := CoarseObservables.cutoffABKModel P hP nu
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have hg : 0 < gamma := M.shellPrefix.gamma_pos
  obtain ⟨Y, Z, hY, hZ, hYtail, hZtail, hdom⟩ :=
    hUpper Chom hChom eps heps gamma hgammaE hgammaHom P hP nu m ell z hell
  let Y₀ := fun ω => max 0 (Y ω)
  let Z₀ := fun ω => max 0 (Z ω)
  let U := Y₀ + Z₀
  have hU : Measurable U := (measurable_const.max hY).add (measurable_const.max hZ)
  have hU0 ω : 0 ≤ U ω := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hY_amp : 0 < eps ^ 2 * (E : ℝ) ^ 2 * gamma :=
    mul_pos (mul_pos (pow_pos heps.1 _) (pow_pos hEp _)) hg
  have hZ_amp : 0 < eps ^ 2 * Real.exp (-(2 * ((E : ℝ)⁻¹) ^ 3 * gamma⁻¹)) :=
    mul_pos (pow_pos heps.1 _) (Real.exp_pos _)
  have hYbound := Composite.composite_eLpNorm_le_gammaMoment (measurable_const.max hY)
    (fun _ => le_max_left _ _) zero_lt_one hY_amp hp
    (Provider.Tail.isBigOWith_max_zero hY_amp hYtail)
  have hZbound := Composite.composite_eLpNorm_le_gammaMoment (measurable_const.max hZ)
    (fun _ => le_max_left _ _) (by norm_num : (0 : ℝ) < 1 / 4) hZ_amp hp
    (Provider.Tail.isBigOWith_max_zero hZ_amp hZtail)
  have hbound : eLpNorm U (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * eps ^ 2 * gamma) := by
    calc
      _ ≤ eLpNorm Y₀ (ENNReal.ofReal p) μ + eLpNorm Z₀ (ENNReal.ofReal p) μ :=
        eLpNorm_add_le ((ENNReal.one_le_ofReal).mpr hp)
      _ ≤ ENNReal.ofReal (C₁ * (eps ^ 2 * (E : ℝ) ^ 2 * gamma)) +
            ENNReal.ofReal (C₂ * (eps ^ 2 * Real.exp (-(2 * ((E : ℝ)⁻¹) ^ 3 * gamma⁻¹)))) :=
        add_le_add hYbound hZbound
      _ ≤ ENNReal.ofReal (C₁ * (eps ^ 2 * (E : ℝ) ^ 2 * gamma)) +
            ENNReal.ofReal (C₂ * (eps ^ 2 * ((E : ℝ) ^ 3 / 2 * gamma))) := by
        gcongr
        exact omission_upper_scale_rare_le hEp hg
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₁.le hY_amp.le)
          (mul_nonneg hC₂.le (mul_nonneg (sq_nonneg _) (mul_nonneg
            (div_nonneg (pow_nonneg hEp.le _) (by norm_num)) hg.le)))]
        congr 1
        dsimp [C]
        ring
  have hLp : MemLp U (ENNReal.ofReal p) μ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hdomU : ∀ᵐ omega ∂μ, ∀ e : Vec d, vecNorm e = 1 →
      ResponseJ (openCube z ((3 : ℝ) ^ ell))
        (Observable.inverseSqrtLoad (effectiveDiffusivity P hP m nu) e)
        (Observable.sqrtLoad (effectiveDiffusivity P hP m nu) e)
        (Cutoff.coefficientCutoff nu.1 m omega).toFun ≤ U omega := by
    filter_upwards [hdom] with omega hw
    intro e he
    exact (hw e he).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  intro _ _ adjoint
  cases adjoint with
  | false =>
    exact ⟨U, hU, hU0, hLp, hbound, hdomU⟩
  | true =>
    have hmp : MeasurePreserving (Cutoff.negateCutoffSample (d := d)) μ μ :=
      ⟨Cutoff.measurable_negateCutoffSample, Cutoff.map_negateCutoffSample_cutoffSampleLaw M⟩
    refine ⟨U ∘ Cutoff.negateCutoffSample, hU.comp hmp.measurable,
      fun omega => hU0 _, hLp.comp_measurePreserving hmp, ?_, ?_⟩
    · rw [eLpNorm_comp_measurePreserving hU.aestronglyMeasurable hmp]
      exact hbound
    · filter_upwards [hmp.quasiMeasurePreserving.ae hdomU] with omega hw
      intro e he
      have hadj : (Cutoff.coefficientCutoff nu.1 m (Cutoff.negateCutoffSample omega)).toFun =
          fun x => Interfaces.Compare.comparisonOrient true (Cutoff.coefficientCutoff nu.1 m omega x) := by
        rw [Cutoff.coefficientCutoff_negateCutoffSample_eq_adjoint]
        funext x
        exact adjointReg_apply _ x
      simpa only [hadj, Function.comp_apply] using hw e he

end SpontaneousStochasticity.Omit
