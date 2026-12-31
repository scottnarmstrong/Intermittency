module

public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceEquation
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceSigma
import SpontaneousStochasticity.Compare.Discharged
import SpontaneousStochasticity.Compare.DerivativeExtraction
import SpontaneousStochasticity.Compare.CorrectorMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The common-event weak Jacobian and independence of the comparison gradient -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Elementwise

private theorem comparison_jacobian_moment {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {F : ShellGradientL2 P} (Z : Fin d → ShellGradientL2 P) {M : ℝ≥0}
    (hZ : ∀ i, eLpNorm (⇑(Z i)) 32 P.toMeasure ≤ M)
    (hweak : ∀ᵐ ω ∂P.toMeasure, ∀ (i k : Fin d) (N : ℕ+),
      HasWeakPartialDerivOn (triadicCube d N) i
        (fun x => shellRealization (⇑F) ω x k) (fun x => shellRealization (⇑(Z i)) ω x k)) :
    ∃ J : ShellSequence d → Mat d, AEStronglyMeasurable J P.toMeasure ∧
      Interfaces.Compare.isComparisonJacobian P F J ∧
      MemLp (fun ω => matrixFrobeniusNorm (J ω)) 32 P.toMeasure ∧
      eLpNorm (fun ω => matrixFrobeniusNorm (J ω)) 32 P.toMeasure ≤ (d : ℝ≥0∞) ^ 2 * M := by
  let J (ω : ShellSequence d) : Mat d := fun k i => Z i ω k
  let X (ω : ShellSequence d) := matrixFrobeniusNorm (J ω)
  let Y : ShellSequence d → ℝ := ∑ _k : Fin d, ∑ i : Fin d, fun ω => ‖Z i ω‖
  have hc (i k : Fin d) : Measurable (fun ω => Z i ω k) :=
    ((continuous_apply k).comp (HilbertVec.continuousLinearEquivVec d).continuous).measurable.comp
      (Lp.stronglyMeasurable (Z i)).measurable
  have hJ : Measurable J := Measurable.of_eval fun k => Measurable.of_eval fun i => hc i k
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hXm : AEStronglyMeasurable X P.toMeasure := by
    unfold X matrixFrobeniusNorm matrixFrobeniusNormSq
    exact (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
      (hc i k).pow_const _).sqrt.aestronglyMeasurable
  have hXY (ω : ShellSequence d) : ‖X ω‖ ≤ Y ω := by
    rw [Real.norm_of_nonneg (matrixFrobeniusNorm_nonneg _)]
    simp only [Y, Finset.sum_apply]
    exact (matrixFrobeniusNorm_le_sum_abs_entries _).trans
      (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => HilbertVec.abs_apply_le_norm _ _)
  have h1 : (1 : ℝ≥0∞) ≤ 32 := by norm_num
  have hnorm : eLpNorm X 32 P.toMeasure ≤ (d : ℝ≥0∞) ^ 2 * M := by
    refine (eLpNorm_mono_real hXm hXY).trans ((eLpNorm_sum_le h1).trans ?_)
    calc
      _ ≤ ∑ _k : Fin d, ∑ _i : Fin d, (M : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro k _
        refine (eLpNorm_sum_le h1).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable (Z i))]
        exact hZ i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
  have hmem : MemLp X 32 P.toMeasure := memLp_iff.mpr (hnorm.trans_lt (by finiteness))
  refine ⟨J, hJ.aestronglyMeasurable, ?_, hmem, hnorm⟩
  exact hweak.mono fun ω hω N k i => hω i k N

/-- At the reference diffusivity the order-64 correction, order-32 Jacobian and
upper-shell independence bounds hold for each of the two stationary gradients. -/
theorem comparisonFieldIIStmt_holds : Interfaces.Compare.comparisonFieldIIStmt := by
  intro ψ hψ d cstar hd hcstar
  obtain ⟨φ, L, heq, _, hL⟩ := comparison_bump_lipschitz hψ
  have hrange : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => heq ht ▸ hψ.2.1 t ht
  have hzero : ∀ t ≥ 1, φ t = 0 :=
    fun t ht => (heq (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  obtain ⟨gamma0, C, hg0, hg032, hC, hdiff⟩ :=
    comparisonCorrector_difference_eLpNorm_le d cstar hcstar hd hL hrange hzero
  refine ⟨(d : ℝ) ^ 2 * C, gamma0, by positivity, hg0, hg032, ?_⟩
  intro gamma c1 hg hsmall P hP ν m h0 hb h
  have hclip := clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd heq
  rw [hclip]
  intro e he adjoint F hF
  let sign : ℝ := if adjoint then -1 else 1
  have hs : |sign| = 1 := by cases adjoint <;> norm_num [sign]
  let F₀ := comparisonCorrector hP ν m h h0 hd hL.continuous hrange hzero sign hs e
  have hF₀ := comparisonCorrector_isShellStationaryGradient hP ν m h h0 hd
    hL.continuous hrange hzero sign hs e
  have hcoeff : (fun ω => (effectiveDiffusivity P hP m ν : ℝ) • (1 : Mat d) +
        (effectiveDiffusivity P hP m ν * sign) • clippedUpperBlock P hP ν m h h0 hd φ ω 0) =
      fun ω => (effectiveDiffusivity P hP m ν : ℝ) • (1 : Mat d) +
        (effectiveDiffusivity P hP m ν : ℝ) • Interfaces.Compare.comparisonOrient adjoint
          (clippedUpperBlock P hP ν m h h0 hd φ ω 0) := by
    funext ω
    rw [comparisonOrient_clippedUpperBlock, smul_smul]
  dsimp only at hF₀
  rw [hcoeff] at hF₀
  obtain ⟨F₁, _, huniq⟩ :=
    (comparisonFieldStationaryEquationStmt_holds d gamma cstar c1 P hP ν m h0 hb ψ hψ adjoint e he).1
  have hclip' := clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0
    (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension heq
  rw [hclip'] at huniq
  have hF_eq : F = F₀ := (huniq F hF).trans (huniq F₀ hF₀).symm
  subst F
  obtain ⟨hFp, hFn⟩ := comparisonCorrector_memLp64 hP ν m h h0 hd hL.continuous hrange hzero sign hs e he
  refine ⟨hFp, ?_, ?_, ?_⟩
  · rw [← ofReal_lpNorm hFp]
    exact ENNReal.ofReal_le_ofReal hFn
  · let scale : ℝ := Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))
    let M : ℝ≥0 := Real.toNNReal (C * scale)
    have hM : (M : ℝ≥0∞) = ENNReal.ofReal (C * scale) := ENNReal.ofNNReal_toNNReal _
    have hZ (i : Fin d) := exists_comparison_spatial_derivative hP F₀ i
      (r := (3 : ℝ) ^ (m + h0) / 2) (by positivity) M (by
        intro δ hδ hδr
        rw [hM]
        have hbound := hdiff gamma hg hsmall P hP ν m c1 hb.2.2.1 hb.2.2.2.1
          h0 hb.2.2.2.2.2.1 hb.2.2.2.2.1 (comparisonBlock_quarter hb) sign hs e he i δ hδ hδr
        simpa only [scale, mul_assoc] using hbound)
    choose Z _ hnorm hweak using hZ
    obtain ⟨J, hJ, hJac, hJp, hJn⟩ :=
      comparison_jacobian_moment Z hnorm (ae_all_iff.mpr hweak)
    refine ⟨J, hJ, hJac, hJp, hJn.trans_eq ?_⟩
    rw [hM, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [scale, mul_assoc]
  · have hm := (comparisonCorrector_measurable_upper hP ν m h h0 hd
      hL.continuous hrange hzero sign hs e).1
    obtain ⟨f, hf, heqf⟩ := hm
    have hdis : Disjoint (Set.Ioc (m + h0) (m + h)) (Set.Iic m) := by
      have hh0 : 1 ≤ h0 := hb.2.2.2.2.2.1
      exact Set.disjoint_left.mpr fun k hk hk' => (not_lt_of_ge
        (le_trans hk' (by omega))) hk.1
    let f' (ω : ShellSequence d) := HilbertVec.ofVec e + f ω
    have hm' : @Measurable _ _ (Interfaces.Compare.comparisonUpperSigma d m h h0) _ f' := by
      change @Measurable _ _ (Shell.restrictionSigma (Set.Ioc (m + h0) (m + h)) Set.univ) _ f'
      rw [comparison_restrictionSigma_univ_eq_indexSigma]
      exact hf.measurable.const_add _
    refine ⟨f', hm', heqf.symm.mono (fun ω hω => congrArg (HilbertVec.ofVec e + ·) hω), ?_⟩
    exact indep_of_indep_of_le_left
      (Shell.indep_restrictionSigma_of_disjoint hP hdis Set.univ Set.univ) hm'.comap_le

end SpontaneousStochasticity.Compare
