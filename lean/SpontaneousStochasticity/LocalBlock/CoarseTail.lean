module

public import SpontaneousStochasticity.LocalBlock.CoarseTests
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Composite.CutoffLargeEllipticity
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Tail bounds for the parent-local coarse tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables Cellprob
open Homogenization.Book.Ch02
open Algsuperdiff.Section3

private theorem localBlock_parentCoarseTests_pullback {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (adjoint : Bool) (ν : {v : ℝ // 0 < v}) :
    let Q := originCube d j
    letI : CompactSpace (closure (openCubeSet Q)) :=
      isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
    letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    let a := fun ω => cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m adjoint ω)
    let M := cutoffABKModel P hP ν
    let b := fun ω => Cutoff.coefficientCutoffTriadicCoeffFamily M m
      (Cutoff.translateCutoffSample z ((if adjoint then Cutoff.negateCutoffSample else id) ω))
    let σ := effectiveDiffusivity P hP m ν
    ∀ᵐ ω : Cutoff.CutoffSample d ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (a ω.1) (scalarMatrix σ.1) =
        HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (b ω) (scalarMatrix σ.1) ∧
      lambdaSq Q (1 / 32) (.finite 1) (a ω.1) = lambdaSq Q (1 / 32) (.finite 1) (b ω) ∧
      LambdaSq Q (1 / 32) (.finite 1) (a ω.1) = LambdaSq Q (1 / 32) (.finite 1) (b ω) := by
  intro Q a M b σ
  have hc : MeasurableEmbedding (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have he : ∀ᵐ ω : Cutoff.CutoffSample d ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ω.1 ∈ OmegaReg d gamma := by
    refine ae_of_ae_map hc.measurable.aemeasurable ?_
    rw [Cutoff.map_cutoffSampleLaw_val M]
    exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [he] with ω hω
  have h := localBlock_parentCoarseTests_agree hP hg W j z hW m adjoint ν ⟨ω.1, hω⟩
  let s := Gauge.cutoffSampleOfOmegaReg hg (Gauge.translateOmegaReg z
    (if adjoint then Gauge.negateOmegaReg ⟨ω.1, hω⟩ else ⟨ω.1, hω⟩))
  have hs : s =
      Cutoff.translateCutoffSample z ((if adjoint then Cutoff.negateCutoffSample else id) ω) := by
    apply Subtype.ext
    cases adjoint <;> rfl
  change _ = HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
    (Cutoff.coefficientCutoffTriadicCoeffFamily M m s) (scalarMatrix σ.1) ∧
      _ = lambdaSq Q (1 / 32) (.finite 1) (Cutoff.coefficientCutoffTriadicCoeffFamily M m s) ∧
      _ = LambdaSq Q (1 / 32) (.finite 1) (Cutoff.coefficientCutoffTriadicCoeffFamily M m s) at h
  rw [hs] at h
  exact h

/-- The good-cell defect and normalized ellipticity tests inherit the
larger-cube cutoff tails on the original shell probability space.
The tested cube can be any contained subwindow of the raw parent.
The ellipticity threshold is the value of the tiling tail at `t = 1`, as in
`sections/05-contraction.tex:452,474–481`. -/
theorem localBlock_parentCoarseTests_tail (d : ℕ) [NeZero d] (cstar δ : ℝ)
    (hcs : 0 < cstar) (hδ : 0 < δ) :
    ∃ γ₀ cδ cΛ : ℝ, 0 < γ₀ ∧ 0 < cδ ∧ 0 < cΛ ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (ℓ : ℕ) (z : Vec d) (adjoint : Bool)
        (W : Set (Vec d)) [CompactSpace (closure W)]
        (hW : openCube z ((3 : ℝ) ^ (m + ℓ)) ⊆ W),
        let j := m + (ℓ : ℤ)
        let Q := originCube d j
        letI : CompactSpace (closure (openCubeSet Q)) :=
          isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
        letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
          (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
        let a := fun ω => cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m adjoint ω)
        let σ := effectiveDiffusivity P hP m ν
        P.toMeasure.real {ω | δ < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
          (a ω) (scalarMatrix σ.1)} ≤ 4 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cδ / γ) ∧
        P.toMeasure.real {ω |
          40 < σ.1 * (lambdaSq Q (1 / 32) (.finite 1) (a ω))⁻¹ ∨
          40 < σ.1⁻¹ * LambdaSq Q (1 / 32) (.finite 1) (a ω)} ≤
            4 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cΛ / γ) := by
  obtain ⟨γ₀, hg₀, _, htail, _⟩ := Composite.cutoff_large_cube_tail_and_moment d cstar hcs
  obtain ⟨cδ, hcδ, htδ⟩ := htail δ hδ
  obtain ⟨cΛ, hcΛ, htΛ⟩ := htail 1 one_pos
  refine ⟨γ₀, cδ, cΛ, hg₀, hcδ, hcΛ, ?_⟩
  intro γ hγ hsmall P hP ν m ℓ z adjoint W inst hW j Q a σ
  let M := cutoffABKModel P hP ν
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let b := fun ω => Cutoff.coefficientCutoffTriadicCoeffFamily M m
    (Cutoff.translateCutoffSample z ((if adjoint then Cutoff.negateCutoffSample else id) ω))
  have hm : Q.scale - (ℓ : ℤ) = m := by change m + (ℓ : ℤ) - (ℓ : ℤ) = m; omega
  have hδ₁ := htδ γ hγ hsmall P hP Q ℓ z adjoint ν
  have hΛ₁ := htΛ γ hγ hsmall P hP Q ℓ z adjoint ν
  dsimp only at hδ₁ hΛ₁
  rw [hm] at hδ₁ hΛ₁
  let E (A : TriadicCoeffFamily d) :=
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) A (scalarMatrix σ.1)
  let Z (A : TriadicCoeffFamily d) := relativeCoarseEllipticity Q A (1 / 32) σ
  have hδ₂ : μ.real {ω | δ < E (b ω)} ≤
      4 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cδ / γ) :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hδ₁
  have hΛ₂ : μ.real {ω | 40 < Z (b ω)} ≤
      4 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cΛ / γ) := by
    have hh := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hΛ₁
    rw [show (10 : ℝ) * (1 + 1) ^ 2 = 40 by norm_num] at hh
    exact hh
  have hc : MeasurableEmbedding (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have hmap : Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) μ =
      P.toMeasure := Cutoff.map_cutoffSampleLaw_val M
  have htest := localBlock_parentCoarseTests_pullback hP hγ W j z hW m adjoint ν
  constructor
  · have he : {ω : Cutoff.CutoffSample d | δ < E (a ω.1)} =ᵐ[μ] {ω | δ < E (b ω)} := by
      filter_upwards [htest] with ω hw
      exact congrArg (fun t => δ < t) hw.1
    change P.toMeasure.real {ω | δ < E (a ω)} ≤ _
    rw [measureReal_def, ← hmap, hc.map_apply]
    exact (measureReal_congr he).le.trans hδ₂
  · rw [measureReal_def, ← hmap, hc.map_apply]
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans hΛ₂
    filter_upwards [htest] with ω hw hfail
    change 40 < σ.1 * (lambdaSq Q (1 / 32) (.finite 1) (a ω.1))⁻¹ ∨
      40 < σ.1⁻¹ * LambdaSq Q (1 / 32) (.finite 1) (a ω.1) at hfail
    rw [hw.2.1, hw.2.2] at hfail
    unfold Z relativeCoarseEllipticity
    rcases hfail with hl | hu
    · exact hl.trans_le (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr σ.2.le)
        (LambdaSq_nonneg Q (b ω) (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible]))))
    · exact hu.trans_le (le_add_of_nonneg_right (mul_nonneg σ.2.le
        (inv_nonneg.mpr (lambdaSq_nonneg Q (b ω) (by norm_num)
          (by norm_num [MultiscaleExponent.IsAdmissible])))))

end SpontaneousStochasticity.LocalBlock
