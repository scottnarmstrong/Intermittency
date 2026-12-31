module

public import SpontaneousStochasticity.Compare.Equation
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Compare.Neumann
import SpontaneousStochasticity.Riesz.InvariantPotential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Lᵖ realization of the projected comparison inverse -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Grad Homogenization MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)} {p : ℝ≥0∞}

/-- On the probability space, regard an Lᵖ class as an L² class without
changing its almost-everywhere representative. -/
@[expose] noncomputable def comparisonLpInclusion (hp : 2 ≤ p) :
    Lp (HilbertVec d) p P.toMeasure →ₗ[ℝ] ShellGradientL2 P :=
  Submodule.inclusion (show Lp.LpSubmodule ℝ (HilbertVec d) p P.toMeasure ≤
      Lp.LpSubmodule ℝ (HilbertVec d) 2 P.toMeasure from Lp.antitone hp)

theorem comparisonLpInclusion_apply (hp : 2 ≤ p) (f : Lp (HilbertVec d) p P.toMeasure) :
    (⇑(comparisonLpInclusion hp f) : ShellSequence d → HilbertVec d) = ⇑f :=
  rfl

variable [Fact (1 ≤ p)]

private noncomputable def comparisonLpProjectionLinear (hp : 2 ≤ p)
    (Q : ShellGradientL2 P →L[ℝ] ShellGradientL2 P)
    (hq : ∀ F : ShellGradientL2 P, MemLp (⇑F) p P.toMeasure →
      MemLp (⇑(Q F)) p P.toMeasure) :
    Lp (HilbertVec d) p P.toMeasure →ₗ[ℝ] Lp (HilbertVec d) p P.toMeasure := by
  let I := comparisonLpInclusion (P := P) hp
  have hm (f : Lp (HilbertVec d) p P.toMeasure) : MemLp (⇑(Q (I f))) p P.toMeasure :=
    hq (I f) (Lp.memLp f)
  refine
    { toFun := fun f => (hm f).toLp _
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ }
  · apply Lp.ext
    filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp,
      Lp.coeFn_add (Q (I f)) (Q (I g)), Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _)]
      with j hsum hf hg hQ hout
    rw [hsum, map_add, map_add, hQ, hout, Pi.add_apply, Pi.add_apply, hf, hg]
  · apply Lp.ext
    filter_upwards [(hm (c • f)).coeFn_toLp, (hm f).coeFn_toLp,
      Lp.coeFn_smul c (Q (I f)), Lp.coeFn_smul c ((hm f).toLp _)] with j hs hf hQ hout
    rw [hs, RingHom.id_apply, map_smul, map_smul, hQ, hout, Pi.smul_apply, Pi.smul_apply, hf]

omit [Fact (1 ≤ p)] in
private theorem comparisonLpProjectionLinear_inclusion (hp : 2 ≤ p)
    (Q : ShellGradientL2 P →L[ℝ] ShellGradientL2 P)
    (hq : ∀ F : ShellGradientL2 P, MemLp (⇑F) p P.toMeasure →
      MemLp (⇑(Q F)) p P.toMeasure) (f : Lp (HilbertVec d) p P.toMeasure) :
    comparisonLpInclusion hp (comparisonLpProjectionLinear hp Q hq f) =
      Q (comparisonLpInclusion hp f) := by
  apply Lp.ext
  rw [comparisonLpInclusion_apply]
  exact (hq (comparisonLpInclusion hp f) (Lp.memLp f)).coeFn_toLp

private noncomputable def comparisonLpMultiplier
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) :
    Lp (HilbertVec d) p P.toMeasure →L[ℝ] Lp (HilbertVec d) p P.toMeasure :=
  (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).holderL P.toMeasure ∞ p p K

private theorem comparisonLpMultiplier_norm
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) :
    ‖comparisonLpMultiplier (p := p) K‖ ≤ ‖K‖ := by
  let B := ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)
  let L := B.holderL P.toMeasure ∞ p p
  have hL : ‖L‖ ≤ 1 :=
    (ContinuousLinearMap.norm_holderL_le B).trans ContinuousLinearMap.norm_id_le
  calc
    ‖comparisonLpMultiplier (p := p) K‖ ≤ ‖L‖ * ‖K‖ := L.le_opNorm K
    _ ≤ 1 * ‖K‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg K)
    _ = ‖K‖ := one_mul _

private theorem comparisonLpMultiplier_inclusion (hp : 2 ≤ p)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (f : Lp (HilbertVec d) p P.toMeasure) :
    comparisonLpInclusion hp (comparisonLpMultiplier K f) =
      shellBoundedCoefficientOperator K (comparisonLpInclusion hp f) := by
  apply Lp.ext
  rw [comparisonLpInclusion_apply]
  have h : (⇑(comparisonLpMultiplier K f) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun j => K j (f j) :=
    (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).coeFn_holder K f
  exact h.trans (ae_shellBoundedCoefficientOperator_apply K (comparisonLpInclusion hp f)).symm

/-- A bounded projection on the L² carrier that also obeys an Lᵖ bound can
be used to solve the signed equation in Lᵖ by a Neumann inverse. -/
theorem exists_comparison_solution_of_projection_bound (hp : 2 ≤ p) {C : ℝ≥0∞}
    (hC : C ≠ ∞)
    (hQ : ∀ F : ShellGradientL2 P, MemLp (⇑F) p P.toMeasure →
      MemLp (⇑(comparisonProjection P F)) p P.toMeasure ∧
        eLpNorm (⇑(comparisonProjection P F)) p P.toMeasure ≤ C * eLpNorm (⇑F) p P.toMeasure)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (hsmall : C.toReal * ‖K‖ ≤ 1 / 4) (sign : ℝ) (hs : |sign| = 1)
    (H : ShellGradientL2 P) (hH : MemLp (⇑H) p P.toMeasure) :
    ∃ V : ShellGradientL2 P, IsComparisonSolution K sign H V ∧ MemLp (⇑V) p P.toMeasure ∧
      lpNorm (⇑V) p P.toMeasure ≤ (4 / 3) * C.toReal * lpNorm (⇑H) p P.toMeasure := by
  let I := comparisonLpInclusion (P := P) hp
  let Q := comparisonProjection P
  let Qₗ := comparisonLpProjectionLinear hp Q (fun F hF => (hQ F hF).1)
  have hIQ (f : Lp (HilbertVec d) p P.toMeasure) : I (Qₗ f) = Q (I f) :=
    comparisonLpProjectionLinear_inclusion _ _ _ f
  have hQnorm (f : Lp (HilbertVec d) p P.toMeasure) : ‖Qₗ f‖ ≤ C.toReal * ‖f‖ := by
    have h := (hQ (I f) (Lp.memLp f)).2
    rw [← hIQ f] at h
    change eLpNorm (⇑(Qₗ f)) p P.toMeasure ≤ C * eLpNorm (⇑f) p P.toMeasure at h
    simpa only [Lp.norm_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top f)) h
  let Qp := Qₗ.mkContinuous C.toReal hQnorm
  have hQp : ‖Qp‖ ≤ C.toReal := Qₗ.mkContinuous_norm_le ENNReal.toReal_nonneg hQnorm
  let M := comparisonLpMultiplier (p := p) K
  let T := sign • Qp.comp M
  have hT : ‖T‖ ≤ 1 / 4 := by
    change ‖sign • Qp.comp M‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hQp (comparisonLpMultiplier_norm K) (norm_nonneg _) ENNReal.toReal_nonneg).trans
        hsmall)
  let Hₚ := hH.toLp _
  have hIH : I Hₚ = H := Lp.ext hH.coeFn_toLp
  obtain ⟨v, hv, hnv, _⟩ := existsUnique_comparison_neumann T hT (-Qp Hₚ)
  use I v
  refine ⟨(isComparisonSolution_iff_projected K sign H _).mpr ?_, Lp.memLp v, ?_⟩
  · have hh := congrArg I hv
    rw [map_add, map_neg] at hh
    change I v + I (sign • Qₗ (M v)) = -I (Qₗ Hₚ) at hh
    rwa [map_smul, hIQ, hIQ, hIH, comparisonLpMultiplier_inclusion] at hh
  · change lpNorm (⇑v) p P.toMeasure ≤ _
    rw [← toReal_eLpNorm, ← Lp.norm_def]
    rw [norm_neg] at hnv
    refine hnv.trans ?_
    have hnp : ‖Hₚ‖ = lpNorm (⇑H) p P.toMeasure := by
      rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae hH.coeFn_toLp]
    have hb := mul_le_mul_of_nonneg_left (hQnorm Hₚ) (by norm_num : (0 : ℝ) ≤ 4 / 3)
    change (4 / 3) * ‖Qp Hₚ‖ ≤ (4 / 3) * (C.toReal * ‖Hₚ‖) at hb
    simpa only [hnp, mul_assoc] using hb

omit [Fact (1 ≤ p)] in
/-- If the load and multiplier admit representatives measurable in the
same invariant σ-algebra, the L² solution has such a representative. -/
theorem comparison_solution_aestronglyMeasurable {gamma cstar : ℝ}
    (hP : ShellLaw d gamma cstar P)
    (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ G.1 G.1 (ShellField.translateSequence y))
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (hK : ‖K‖ ≤ 1 / 4)
    (hKm : @AEStronglyMeasurable _ _ _ G.1 _ (⇑K) P.toMeasure)
    (sign : ℝ) (hs : |sign| = 1) (H V : ShellGradientL2 P)
    (hH : @AEStronglyMeasurable _ _ _ G.1 _ (⇑H) P.toMeasure)
    (hV : IsComparisonSolution K sign H V) :
    @AEStronglyMeasurable _ _ _ G.1 _ (⇑V) P.toMeasure := by
  let S := lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure
  let : Fact (G.1 ≤ MeasurableSpace.pi) := ⟨G.2⟩
  let Q := comparisonProjection P
  let M := shellBoundedCoefficientOperator K
  let T := sign • Q.comp M
  have hM : ‖M‖ ≤ ‖K‖ := by
    have he : comparisonLpMultiplier (p := 2) K = M := by
      ext f : 1
      exact comparisonLpMultiplier_inclusion (le_rfl : (2 : ℝ≥0∞) ≤ 2) K f
    rw [← he]
    exact comparisonLpMultiplier_norm K
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le _ v
  have hT : ‖T‖ ≤ 1 / 4 := by
    change ‖sign • Q.comp M‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hQ (hM.trans hK) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hQS {f : ShellGradientL2 P} (hf : f ∈ S) : Q f ∈ S :=
    Riesz.shellPotentialProjection_mem_lpMeas hP G hshift hf
  have hMS {f : ShellGradientL2 P} (hf : f ∈ S) : M f ∈ S := by
    have hf' := mem_lpMeas_iff_aestronglyMeasurable.mp hf
    have hcont : Continuous (Function.uncurry fun (L : HilbertVec d →L[ℝ] HilbertVec d)
        (v : HilbertVec d) => L v) :=
      continuous_fst.clm_apply continuous_snd
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hcont.comp_aestronglyMeasurable₂ hKm hf').congr (ae_shellBoundedCoefficientOperator_apply K f).symm)
  have hTS (f : ShellGradientL2 P) (hf : f ∈ S) : T f ∈ S :=
    S.smul_mem sign (hQS (hMS hf))
  let Tₛ := T.restrict hTS
  have hTₛ : ‖Tₛ‖ ≤ 1 / 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    change ‖T (f : ShellGradientL2 P)‖ ≤ (1 / 4) * ‖(f : ShellGradientL2 P)‖
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  let b : S := ⟨-Q H, S.neg_mem (hQS (mem_lpMeas_iff_aestronglyMeasurable.mpr hH))⟩
  obtain ⟨v, hv, _, _⟩ := existsUnique_comparison_neumann Tₛ hTₛ b
  have hv' : (v : ShellGradientL2 P) + T v = -Q H := congrArg Subtype.val hv
  obtain ⟨_, _, _, huniq⟩ := existsUnique_comparison_solution_two K hK sign hs H
  have he := (huniq V hV).trans (huniq v ((isComparisonSolution_iff_projected K sign H _).mpr hv')).symm
  rw [he]
  exact mem_lpMeas_iff_aestronglyMeasurable.mp v.property

end SpontaneousStochasticity.Compare
