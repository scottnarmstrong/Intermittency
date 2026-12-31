module

public import SpontaneousStochasticity.Compare.Corrector
public import SpontaneousStochasticity.Compare.LpInverse
import SpontaneousStochasticity.Compare.Radius
import SpontaneousStochasticity.CoarseObservables.Model

/-! # The order-64 norm and upper-shell dependence of the correctors -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem ae_comparisonCorrectorLoad_realization (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (sign : ℝ) (e : Vec d) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    (⇑(comparisonCorrectorLoad K sign e) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun j => sign • shellSkewOperator (clippedUpperBlock P hP nu m h h0 hd psi) j
        (HilbertVec.ofVec e) := by
  intro K
  filter_upwards [ae_comparisonCorrectorLoad K sign e,
    ae_clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero] with j h₁ h₂
  change _ = _ at h₁
  rw [h₁, h₂]

/-- The signed comparison gradients and corrections admit upper-shell
measurable representatives. This locality uses the L² uniqueness alone. -/
theorem comparisonCorrector_measurable_upper (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (sign : ℝ) (hs : |sign| = 1) (e : Vec d) :
    @AEStronglyMeasurable _ _ _ (shellIndexSigma (Set.Ioc (m + h0) (m + h))) MeasurableSpace.pi
      (⇑(comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e)) P.toMeasure ∧
    @AEStronglyMeasurable _ _ _ (shellIndexSigma (Set.Ioc (m + h0) (m + h))) MeasurableSpace.pi
      (⇑(comparisonGradient hP nu m h h0 hd hcont hpsi hzero sign hs e)) P.toMeasure := by
  let I := Set.Ioc (m + h0) (m + h)
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma I, shellIndexSigma_le_borel I⟩
  let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
  let H := comparisonCorrectorLoad K sign e
  let F := comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e
  have hm := clippedUpperBlock_measurable_upper hP nu m h h0 hd hcont 0
  have hK₀ := stronglyMeasurable_shellSkewOperator_of_measurable_at_origin (m := G) hm
  have hKm : @AEStronglyMeasurable _ _ _ G.1 MeasurableSpace.pi (⇑K) P.toMeasure :=
    hK₀.aestronglyMeasurable.congr
      (ae_clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero).symm
  have hact : Continuous (fun L : HilbertVec d →L[ℝ] HilbertVec d =>
      sign • L (HilbertVec.ofVec e)) :=
    (continuous_id.clm_apply continuous_const).const_smul sign
  have hH₀ := hact.comp_stronglyMeasurable hK₀
  have hHm : @AEStronglyMeasurable _ _ _ G.1 MeasurableSpace.pi (⇑H) P.toMeasure :=
    hH₀.aestronglyMeasurable.congr
      (ae_comparisonCorrectorLoad_realization hP nu m h h0 hd hcont hpsi hzero sign e).symm
  have hK := (norm_clippedUpperBlockOperator_le hP nu m h h0 hd hcont hpsi hzero).trans
    ((comparisonRadius_le_tenth hd).trans (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4))
  have hFm := comparison_solution_aestronglyMeasurable hP G
    (comparison_translate_measurable_shellIndex I) K hK hKm sign hs H F hHm
    (comparisonCorrector_spec hP nu m h h0 hd hcont hpsi hzero sign hs e)
  refine ⟨hFm, ?_⟩
  have hconst : @AEStronglyMeasurable _ _ _ G.1 MeasurableSpace.pi
      (⇑(Lp.const 2 P.toMeasure (HilbertVec.ofVec e))) P.toMeasure :=
    aestronglyMeasurable_const.congr
      (Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)).symm
  exact (hconst.add hFm).congr (Lp.coeFn_add _ _).symm

private theorem comparison_indepFun_lower_of_measurable_upper
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh0 : 0 ≤ h0)
    {F : ShellSequence d → HilbertVec d}
    (hF : @AEStronglyMeasurable _ _ _ (shellIndexSigma (Set.Ioc (m + h0) (m + h))) _
      F P.toMeasure)
    {E : Type*} [MeasurableSpace E] {L : ShellSequence d → E}
    (hL : @Measurable _ _ (shellIndexSigma (Set.Iic m)) _ L) :
    IndepFun F L P.toMeasure := by
  obtain ⟨f, hf, he⟩ := hF
  have hdis : Disjoint (Set.Ioc (m + h0) (m + h)) (Set.Iic m) :=
    Set.disjoint_left.mpr fun k hk hk' => (not_lt_of_ge (le_trans hk' (by omega))) hk.1
  have hind := indep_shellIndexSigma_of_disjoint (CoarseObservables.cutoffABKModel P hP nu) hdis
  have h : IndepFun f L P.toMeasure :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hf.measurable.comap_le) hL.comap_le
  exact h.congr he.symm EventuallyEq.rfl

/-- Each signed gradient is independent of every lower-shell observable. -/
theorem comparisonGradient_indepFun_lower (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (sign : ℝ) (hs : |sign| = 1) (e : Vec d)
    {E : Type*} [MeasurableSpace E] {L : ShellSequence d → E}
    (hL : @Measurable _ _ (shellIndexSigma (Set.Iic m)) _ L) :
    IndepFun (⇑(comparisonGradient hP nu m h h0 hd hcont hpsi hzero sign hs e)) L P.toMeasure :=
  comparison_indepFun_lower_of_measurable_upper hP nu m h h0 hh0
    (comparisonCorrector_measurable_upper hP nu m h h0 hd hcont hpsi hzero sign hs e).2 hL

/-- The order-64 corrector estimate, conditional on `l.stationary.riesz` in the form of
`Riesz.shellPotentialProjection_memLp_eLpNorm_le_norm64`. -/
theorem comparisonCorrector_memLp64_cond
    (hProjection : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hd : 2 ≤ d) (_hP : ShellLaw d gamma cstar P)
      (F : ShellGradientL2 P), MemLp (⇑F) 64 P.toMeasure →
        let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        MemLp (⇑(Q F)) 64 P.toMeasure ∧
          eLpNorm (⇑(Q F)) 64 P.toMeasure ≤
            ‖EuclideanProjection.euclideanGradientProjection64 hd‖ₑ * eLpNorm (⇑F) 64 P.toMeasure)
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1)
    (e : Vec d) (he : vecNorm e = 1) :
    let F := comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e
    MemLp (⇑F) 64 P.toMeasure ∧ lpNorm (⇑F) 64 P.toMeasure ≤ 1 / 3 := by
  intro F
  let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
  let H := comparisonCorrectorLoad K sign e
  let c := ‖EuclideanProjection.euclideanGradientProjection64 hd‖
  let rho := comparisonRadius hd
  have hrho : 0 < rho := comparisonRadius_pos_of_dimension hd
  have hc : 0 < c := comparison_euclideanProjection64_norm_pos hd
  have hρb : c * rho ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right (1 / 10) (1 / (4 * c))) hc.le).trans_eq ?_
    field_simp
  have hK := norm_clippedUpperBlockOperator_le hP nu m h h0 hd hcont hpsi hzero
  have hsmall : (‖EuclideanProjection.euclideanGradientProjection64 hd‖ₑ).toReal * ‖K‖ ≤ 1 / 4 := by
    rw [toReal_enorm]
    exact (mul_le_mul_of_nonneg_left hK hc.le).trans hρb
  have hconst : ‖HilbertVec.ofVec e‖ = 1 := he
  have hHpt : ∀ᵐ j ∂P.toMeasure, ‖H j‖ ≤ rho := by
    filter_upwards [ae_comparisonCorrectorLoad_realization hP nu m h h0 hd hcont hpsi hzero sign e] with j hj
    change H j = _ at hj
    rw [hj, norm_smul, Real.norm_eq_abs, hs, one_mul]
    refine ((shellSkewOperator _ j).le_opNorm _).trans ?_
    rw [hconst, mul_one, norm_shellSkewOperator_eq_matrixOperatorNorm]
    exact (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
      (comparisonClip_frobenius_le hrho hpsi hzero _)
  have hHp : MemLp (⇑H) 64 P.toMeasure := MemLp.of_bound (Lp.aestronglyMeasurable H) rho hHpt
  have hHnorm : lpNorm (⇑H) 64 P.toMeasure ≤ rho := by
    let Hp := hHp.toLp _
    have hb : ∀ᵐ j ∂P.toMeasure, ‖Hp j‖ ≤ rho := by
      filter_upwards [hHp.coeFn_toLp, hHpt] with j hj hb
      exact (congrArg norm hj).le.trans hb
    have hn := Lp.norm_le_of_ae_bound hrho.le hb
    rw [Lp.norm_def, eLpNorm_congr_ae hHp.coeFn_toLp, toReal_eLpNorm] at hn
    simpa [measureUnivNNReal, isProbabilityMeasure_iff.1 (inferInstance : IsProbabilityMeasure P.toMeasure)] using hn
  let : Fact (1 ≤ (64 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨V, hV, hVp, hnorm⟩ := exists_comparison_solution_of_projection_bound
    (by norm_num : (2 : ℝ≥0∞) ≤ 64) enorm_ne_top (hProjection hd hP) K hsmall sign hs H hHp
  obtain ⟨_, _, huniq⟩ := existsUnique_comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e
  have heq : F = V := (huniq F (comparisonCorrector_spec hP nu m h h0 hd hcont hpsi hzero sign hs e)).trans
    (huniq V hV).symm
  rw [heq]
  refine ⟨hVp, hnorm.trans ?_⟩
  rw [toReal_enorm, mul_assoc]
  have hle : c * lpNorm (⇑H) 64 P.toMeasure ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hHnorm hc.le).trans hρb
  exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_eq (by norm_num)

end SpontaneousStochasticity.Compare
