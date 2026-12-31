module

public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Blocks.RetainedSums
import Mathlib.Analysis.Normed.Group.Continuity

/-! # Transporting omission estimates to the adjoint orientation -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Blocks Diffstat Filter
open scoped ENNReal Topology

private theorem omission_negate_negate {d : ℕ} (ω : ShellSequence d) :
    ShellField.negateSequence (ShellField.negateSequence ω) = ω := by
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- Reflection of every shell changes the sign of the retained field,
including at samples where the sum has been assigned its zero value. -/
theorem omission_retained_negation {d : ℕ} (b : ℤ) (omitted flip : Finset ℤ)
    (ω : ShellSequence d) (x : Vec d) :
    retainedShellSum b omitted flip (ShellField.negateSequence ω) x =
      -retainedShellSum b omitted flip ω x := by
  let T := ShellField.negateSequence (d := d)
  have he (ω' : ShellSequence d) (N : ℕ) :
      retainedShellPartial b omitted flip N (T ω') = -retainedShellPartial b omitted flip N ω' := by
    apply ContinuousMap.ext
    intro x
    simp only [retainedShellPartial_apply, ContinuousMap.neg_apply, T, ShellField.negateSequence_apply,
      ShellField.negate_apply, smul_neg, Finset.sum_neg_distrib]
  have hlim {ω' : ShellSequence d} {f : C(Vec d, Mat d)}
      (hf : Tendsto (fun N => retainedShellPartial b omitted flip N ω') atTop (𝓝 f)) :
      Tendsto (fun N => retainedShellPartial b omitted flip N (T ω')) atTop (𝓝 (-f)) := by
    simpa only [he] using hf.neg
  by_cases hc : ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N ω) atTop (𝓝 f)
  · obtain ⟨f, hf⟩ := hc
    rw [retainedShellSum_eq_of_tendsto hf, retainedShellSum_eq_of_tendsto (hlim hf)]
    rfl
  · have hc' : ¬ ∃ f, Tendsto (fun N => retainedShellPartial b omitted flip N (T ω)) atTop (𝓝 f) := by
      rintro ⟨f, hf⟩
      apply hc
      have h := hlim hf
      change Tendsto (fun N => retainedShellPartial b omitted flip N
        (ShellField.negateSequence (ShellField.negateSequence ω))) atTop (𝓝 (-f)) at h
      rw [omission_negate_negate] at h
      exact ⟨-f, h⟩
    rw [retainedShellSum_eq_zero_of_not_convergent hc, retainedShellSum_eq_zero_of_not_convergent hc',
      ContinuousMap.zero_apply, neg_zero]

private theorem omission_reflect_smoothed {d : ℕ} (g : ShellSequence d → ℝ)
    (ψ : Vec d → ℝ) (ω : ShellSequence d) :
    shellSmoothedGradient g ψ (ShellField.negateSequence ω) =
      shellSmoothedGradient (g ∘ ShellField.negateSequence) ψ ω := by
  simp only [shellSmoothedGradient, shellKernelAverage, shellRealization, Function.comp_apply,
    Shell.translate_negate]

/-- The order-two pullback by simultaneous shell sign reversal. -/
noncomputable def omissionReflect {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) : ShellGradientL2 P →ₗᵢ[ℝ] ShellGradientL2 P :=
  Lp.compMeasurePreservingₗᵢ ℝ ShellField.negateSequence (Shell.measurePreserving_negate hP)

private theorem omission_reflect_ae {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P) (F : ShellGradientL2 P) :
    (⇑(omissionReflect hP F) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      F ∘ ShellField.negateSequence :=
  Lp.coeFn_compMeasurePreserving F (Shell.measurePreserving_negate hP)

private theorem omission_reflect_potential {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {F : ShellGradientL2 P} (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    omissionReflect hP F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨MeasurableSpace.pi, le_rfl⟩
  let V := (shellPotentialSpace P m).toSubmodule
  let S := Submodule.span ℝ (shellPotentialGenerators P m)
  let T := (omissionReflect hP).toContinuousLinearMap
  have hspan : S.map T.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.2
    rintro u ⟨g, ψ, B, hg, hB, hψ, hψc, hu⟩
    let g' := g ∘ ShellField.negateSequence
    have hg' : Measurable g' := hg.comp ShellField.measurable_negateSequence
    have hB' (ω : ShellSequence d) : ‖g' ω‖ ≤ B := hB _
    have hmem := memLp_shellSmoothedGradient (P := P) hg' hB' (hψ.of_le (by simp)) hψc
    let v := hmem.toLp (shellSmoothedGradient g' ψ)
    have hv : v ∈ V := mem_shellPotentialSpace_generator hg' hB' hψ hψc
    have huv : omissionReflect hP u = v := by
      apply Lp.ext
      filter_upwards [omission_reflect_ae hP u,
        (Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae_eq_comp hu,
        hmem.coeFn_toLp] with ω h₁ h₂ h₃
      rw [h₁, h₂, h₃]
      exact omission_reflect_smoothed g ψ ω
    change omissionReflect hP u ∈ V
    rwa [huv]
  have hc : S.topologicalClosure.map T.toLinearMap ≤ V :=
    (S.topologicalClosure_map T).trans
      (Submodule.topologicalClosure_minimal _ hspan (shellPotentialSpace P m).isClosed')
  exact hc ⟨F, hF, rfl⟩

/-- The adjoint corrector is the origin corrector composed with simultaneous
shell sign reversal. This transports moment estimates without changing
their normalization or their disorder threshold. -/
theorem omission_adjoint_by_reflection {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (hneg : ∀ ω, κ (ShellField.negateSequence ω) 0 = -κ ω 0)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    (stationaryCorrection hP (stationarySkewField_neg hκ) ν e : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] stationaryCorrection hP hκ ν e ∘ ShellField.negateSequence := by
  let F := stationaryCorrection hP hκ ν e
  let A := fun ω => ν.1 • (1 : Mat d) + κ ω 0
  let B := fun ω => ν.1 • (1 : Mat d) + -κ ω 0
  let T := ShellField.negateSequence (d := d)
  have hF := stationaryCorrection_spec hP hκ ν e
  have hFt : IsShellStationaryGradient P B e (omissionReflect hP F) := by
    refine ⟨omission_reflect_potential hP hF.1, ?_⟩
    intro g hg hgb ψ hψ hψc
    let g' := g ∘ T
    have hg' : Measurable g' := hg.comp ShellField.measurable_negateSequence
    have hb' : ∃ B, ∀ ω, ‖g' ω‖ ≤ B := by obtain ⟨C, hC⟩ := hgb; exact ⟨C, fun ω => hC (T ω)⟩
    let f := fun ω => vecDot (matVecMul (A ω) (e + (F ω).toVec))
      (shellSmoothedGradient g' ψ ω).toVec
    have hzero : (∫ ω, f ω ∂P.toMeasure) = 0 := hF.2 g' hg' hb' ψ hψ hψc
    have hf : Measurable f := by
      let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
      have hm : Measurable A := ((measurable_pi_apply (0 : Vec d)).comp hκ.1).const_add _
      have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
      have hGrad : Measurable (fun ω => (shellSmoothedGradient g' ψ ω).toVec) :=
        (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
          ((measurable_shellKernelAverage (continuous_shellKernelGradient hψ₁).measurable hg').neg)
      have hVec : Measurable (fun ω => e + (F ω).toVec) := measurable_const.add
        ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp (Lp.stronglyMeasurable F).measurable)
      unfold f vecDot matVecMul
      apply Finset.measurable_sum
      intro i _
      refine (Finset.measurable_sum _ fun j _ => ?_).mul ((measurable_pi_apply i).comp hGrad)
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)).mul
        ((measurable_pi_apply j).comp hVec)
    have hmp := Shell.measurePreserving_negate hP
    have hI := integral_map (μ := P.toMeasure) hmp.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hmp.map_eq] at hI
    rw [← hzero, hI]
    apply integral_congr_ae
    filter_upwards [omission_reflect_ae hP F] with ω hω
    dsimp only [f, A, B, T, Function.comp_apply] at hω ⊢
    rw [hω, hneg, omission_reflect_smoothed]
    have heq : g' ∘ ShellField.negateSequence = g :=
      funext fun ω => congrArg g (omission_negate_negate ω)
    rw [heq]
  have hEq : omissionReflect hP F = stationaryCorrection hP (stationarySkewField_neg hκ) ν e :=
    (existsUnique_stationaryCorrection hP (stationarySkewField_neg hκ) ν e).unique hFt
      (stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν e)
  rw [← hEq]
  exact omission_reflect_ae hP F

end SpontaneousStochasticity.Omit
