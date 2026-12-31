module

public import SpontaneousStochasticity.Omit.UpperScales
public import Homogenization.Book.Ch02.HomogenizationError
import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import SpontaneousStochasticity.Gridholder.ABK
import Homogenization.Internal.Ch02.Adapters
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The two scalar response orders on an upper tile -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02
open Interfaces.Omit MeasureTheory
open scoped ENNReal

private theorem omission_openCube_eq_openCubeSet {d : ℕ} (W : Homogenization.TriadicCube d) :
    openCube (triadicCubeShift W) ((3 : ℝ) ^ W.scale) = openCubeSet W := by
  rw [← Gridholder.gridholder_cubeSetAt_eq_openCube,
    Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet]
  exact (openCubeSet_eq_translateSet_originCube_of_triadicCube W).symm

/-- On an upper tile, the doubled response has an order-`p` envelope of
size `C ε² γ`. Its two scalar legs use the cutoff coefficient and its
transpose at the same cutoff diffusivity. This is the last step of
`sections/05-contraction.tex:224` before the weighted sum. -/
theorem exists_omission_upper_tile_moment (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ E : {E : ℝ // 1 ≤ E}, 15 * cstar⁻¹ ≤ (E : ℝ) ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Chom : ℝ), isOmissionHomogenizationConstant d Chom →
      ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ gamma : ℝ, gamma ≤ ((E : ℝ)⁻¹) ^ 10 →
        gamma ≤ Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * eps ^ 2 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (m : ℤ) (W : Homogenization.TriadicCube d),
        m + omissionFirstWidth Chom eps / 2 ≤ W.scale →
        let M := CoarseObservables.cutoffABKModel P hP nu
        let μ := (Cutoff.cutoffSampleLaw M).toMeasure
        ∃ U : Cutoff.CutoffSample d → ℝ, Measurable U ∧ (∀ ω, 0 ≤ U ω) ∧
          eLpNorm U (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * eps ^ 2 * gamma) ∧
          ∀ᵐ ω ∂μ, normalizedBlockResponseMax W
            (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω)
            (scalarMatrix (effectiveDiffusivity P hP m nu)) ≤ U ω := by
  obtain ⟨E, hE, hmoment⟩ := exists_omission_upper_scale_moment d cstar hcstar
  refine ⟨E, hE, ?_⟩
  intro p hp
  obtain ⟨C, hC, hresponse⟩ := hmoment p hp
  refine ⟨2 * C, by positivity, ?_⟩
  intro Chom hChom eps heps gamma hgammaE hgammaHom P hP nu m W hW
  let M := CoarseObservables.cutoffABKModel P hP nu
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let σ := effectiveDiffusivity P hP m nu
  have hg : 0 < gamma := M.shellPrefix.gamma_pos
  have h := hresponse Chom hChom eps heps gamma hgammaE hgammaHom P hP nu m W.scale
    (triadicCubeShift W) hW
  obtain ⟨U, hU, hU₀, _, hUb, hprim⟩ := h false
  obtain ⟨V, hV, hV₀, _, hVb, hadj⟩ := h true
  refine ⟨U + V, hU.add hV, fun ω => add_nonneg (hU₀ ω) (hV₀ ω), ?_, ?_⟩
  · refine (eLpNorm_add_le ((ENNReal.one_le_ofReal).mpr hp)).trans ?_
    refine (add_le_add hUb hVb).trans_eq ?_
    have hpos : 0 ≤ C * eps ^ 2 * gamma := mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hg.le
    rw [← ENNReal.ofReal_add hpos hpos]
    congr 1
    ring
  · filter_upwards [hprim, hadj] with ω hUω hVω
    let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m ω
    have hc (e : Vec d) (he : vecNorm e = 1) :
        responseJ (cubeDomain W) (a.coeffOn W)
          (Observable.inverseSqrtLoad σ e) (Observable.sqrtLoad σ e) ≤ U ω := by
      rw [Internal.Ch02.book_responseJ_eq_ResponseJ]
      have h := hUω e he
      rw [omission_openCube_eq_openCubeSet] at h
      exact h
    have hct (e : Vec d) (he : vecNorm e = 1) :
        responseJ (cubeDomain W) (a.coeffOn W).transpose
          (Observable.inverseSqrtLoad σ e) (Observable.sqrtLoad σ e) ≤ V ω := by
      rw [Internal.Ch02.book_responseJ_eq_ResponseJ]
      have h := hVω e he
      rw [omission_openCube_eq_openCubeSet] at h
      exact h
    have hA := Provider.Localization.breakdownLegA_le_of_paired_bound W a σ
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hU₀ ω))
      (fun _ hv => Provider.MultiscaleEstimate.responseJ_le_two_mul_of_forall_unit _
        σ (hU₀ ω) hc hv)
    have hB := Provider.Localization.breakdownLegB_le_of_paired_bound W a σ
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hV₀ ω))
      (fun _ hv => Provider.MultiscaleEstimate.responseJ_le_two_mul_of_forall_unit _
        σ (hV₀ ω) hct hv)
    have hself : W ∈ descendantsAtScale W W.scale := by simp
    have hb := Provider.Localization.normalizedBlockResponseMax_le_breakdownLegA_add_breakdownLegB
      a (Observable.isotropicComparatorMatrix σ) hself
    change normalizedBlockResponseMax W a (Observable.isotropicComparatorMatrix σ) ≤ U ω + V ω
    linarith only [hb, hA, hB]

end SpontaneousStochasticity.Omit
