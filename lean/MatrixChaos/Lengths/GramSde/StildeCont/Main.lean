module

public import MatrixChaos.Lengths.GramSde.StildeLaw.Process
public import MatrixChaos.Frozen.Defs.symTracelessPart
import MatrixChaos.Lengths.GramSde.StildeCont.Version
import MatrixChaos.Lengths.GramSde.StildeCont.Future
import MatrixChaos.Lengths.GramSde.StildeCont.Transfer
import MatrixChaos.Lengths.GramSde.StildeLaw.Indep
import MatrixChaos.Common.Ito.Exist.Conv
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Tensor.Gaussian.LinearImage
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-! # The Brownian motion `S̃ = ∫ Oᵗ dS O`

For `S` a Brownian motion on `𝔭` adapted to `𝓕` with increments independent of the past, and `O`
orthogonal, adapted and continuous, the `L²` limit `M` of the sums `∑ O_jᵗ ΔS_j O_j`
(`gram_exists_process_law`) has a version `S̃` with continuous symmetric traceless paths which is a
Brownian motion on `𝔭` with the same covariance, adapted to `𝓕`, with future independent of `𝓕_t`
(`sections/06-pf-brownian.tex:47`, `sections/01-statements.tex:196-197`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 : ℝ}

private theorem gram_symTracelessPart_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    (symTracelessPart A)ᵀ = symTracelessPart A := by
  simp only [symTracelessPart, transpose_sub, transpose_smul, transpose_add, transpose_transpose,
    transpose_one, add_comm]

private theorem gram_symTracelessPart_trace (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (symTracelessPart A).trace = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp [symTracelessPart, trace_sub, trace_smul, trace_add, trace_transpose, hd']
  ring

private theorem gram_symTracelessPart_of_symm (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A)
    (htr : A.trace = 0) : symTracelessPart A = A := by
  simp only [symTracelessPart, hA, htr, zero_div, zero_smul, sub_zero]
  rw [← two_smul ℝ A, smul_smul]
  norm_num

private theorem gram_continuous_symTracelessPart :
    Continuous (symTracelessPart (d := d)) :=
  Tensor.symTracelessPartLinear.continuous_of_finiteDimensional

omit [IsProbabilityMeasure P] in
/-- An adapted a.e. version: if `f` is measurable and a.e. equal to an `𝓕_t`-measurable `g`, and
`𝓕_t` contains the null sets, then `f` is `𝓕_t`-measurable. -/
private theorem gram_measurable_of_ae_eq {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0}
    (h𝓕 : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[𝓕 t] N)
    {f g : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) (hg : Measurable[𝓕 t] g)
    (h : f =ᵐ[P] g) : Measurable[𝓕 t] f := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact (measurable_sup_nullSets_of_ae_eq (𝓕.le t) hf hg h).mono
    (sup_le le_rfl (MeasurableSpace.generateFrom_le fun N hN => h𝓕 N hN.1 hN.2)) le_rfl

/-- **The continuous symmetric version `S̃` of the integral process.** -/
theorem gram_exists_brownian (hd : 2 ≤ d) (hS : IsSlBrownian P S σS2 0)
    (hSs : ∀ t ω, (S t ω)ᵀ = S t ω) (hSa : ∀ t, Measurable[𝓕 t] (S t))
    (hind : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
    (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))
    (hOc : ∀ᵐ ω ∂P, Continuous fun t => O t ω)
    (h𝓕 : ∀ t N, MeasurableSet N → P N = 0 → MeasurableSet[𝓕 t] N) :
    ∃ T : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsSlBrownian P T σS2 0 ∧
      (∀ t ω, (T t ω)ᵀ = T t ω) ∧ (∀ t, Measurable[𝓕 t] (T t)) ∧
      (∀ t, Indep (⨆ s, MeasurableSpace.comap (fun ω => T (t + s) ω - T t ω) inferInstance)
        (𝓕 t) P) ∧
      ∀ s t, s ≤ t →
        TendstoInL2 P (fun n : ℕ => fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω)
          atTop (fun ω => T t ω - T s ω) := by
  have hd0 : 0 < d := by omega
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  obtain ⟨M, hMm, hM0, hMad, hL⟩ := gram_exists_process_law hd hS hSa hind hOrth hOa hOc
  have hid (s t : ℝ≥0) (hst : s ≤ t) :
      IdentDistrib (fun ω => M t ω - M s ω) (fun ω => S t ω - S s ω) P P := (hL s t hst).2.2
  obtain ⟨Y, hYm, hYc, hYM⟩ := gram_exists_continuous_version hS hMm fun s u =>
    hid s (s + u) le_self_add
  -- `M t` is a.s. symmetric and traceless
  have hA : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | Aᵀ = A ∧ A.trace = 0} := by
    have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
    exact ((isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (isClosed_eq (continuous_id.matrix_trace) continuous_const)).measurableSet
  have hmem (t : ℝ≥0) : ∀ᵐ ω ∂P, (M t ω)ᵀ = M t ω ∧ (M t ω).trace = 0 := by
    have h := (hid 0 t zero_le).measure_mem_eq hA
    have h1 : P ((fun ω => S t ω - S 0 ω) ⁻¹' {A | Aᵀ = A ∧ A.trace = 0}) = 1 := by
      rw [show (fun ω => S t ω - S 0 ω) ⁻¹' {A | Aᵀ = A ∧ A.trace = 0} = Set.univ from
        Set.eq_univ_of_forall fun ω => ⟨by simp [hSs], by simp [hS.traceless]⟩, measure_univ]
    rw [h1] at h
    have h2 := (ae_iff.2 ((prob_compl_eq_zero_iff (measurableSet_preimage (hMm t |>.sub (hMm 0)) hA)).2 h))
    filter_upwards [h2, hM0] with ω hω h0
    simpa [h0] using hω
  set T : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω => symTracelessPart (Y t ω) with hT
  have hTM (t : ℝ≥0) : T t =ᵐ[P] M t := by
    filter_upwards [hYM t, hmem t] with ω h1 h2
    simp only [hT, h1, gram_symTracelessPart_of_symm _ h2.1 h2.2]
  have hTm (t : ℝ≥0) : Measurable (T t) := gram_continuous_symTracelessPart.measurable.comp (hYm t)
  have hT0 : ∀ᵐ ω ∂P, T 0 ω = 0 := by filter_upwards [hTM 0, hM0] with ω h1 h2 using h1.trans h2
  have hTsub (s t : ℝ≥0) : (fun ω => T t ω - T s ω) =ᵐ[P] fun ω => M t ω - M s ω := by
    filter_upwards [hTM s, hTM t] with ω h1 h2 using by rw [h1, h2]
  have hTad (t : ℝ≥0) : Measurable[𝓕 t] (T t) := by
    obtain ⟨F, hF, hFe⟩ := hMad t
    refine gram_measurable_of_ae_eq (h𝓕 t) (hTm t) hF ((hTM t).trans ?_)
    filter_upwards [hFe, hM0] with ω h1 h2
    rw [← h1, h2, sub_zero]
  have hTi (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => T t ω - T s ω) inferInstance) (𝓕 s) P :=
    gram_indep_comap_congr (hTsub s t).symm (hL s t hst).2.1
  have hTid (s t : ℝ≥0) (hst : s ≤ t) :
      IdentDistrib (fun ω => T t ω - T s ω) (fun ω => S t ω - S s ω) P P :=
    (IdentDistrib.of_ae_eq ((hTm t).sub (hTm s)).aemeasurable (hTsub s t)).trans (hid s t hst)
  have hTS (t : ℝ≥0) : IdentDistrib (T t) (S t) P P := by
    refine (IdentDistrib.of_ae_eq (hTm t).aemeasurable ?_).trans
      ((hTid 0 t zero_le).trans (IdentDistrib.of_ae_eq (((hS.measurable t).sub (hS.measurable 0))
        |>.aemeasurable) ?_))
    · filter_upwards [hT0] with ω h0 using by simp [h0]
    · filter_upwards [hS.zero] with ω h0 using by simp [h0]
  have hTind := gram_hasIndepIncrements_of_past hTad hTi
  have hSg : IsGaussianProcess (E := Fin d → Fin d → ℝ) S P := hS.gaussian
  have hTg : IsGaussianProcess (E := Fin d → Fin d → ℝ) T P :=
    HasIndepIncrements.isGaussianProcess
      (fun t => gram_hasGaussianLaw_of_identDistrib (hTS t) (hSg.hasGaussianLaw_eval t))
      hT0 hTind
  refine ⟨T, ⟨hTm, fun ω => ?_, hT0, fun t ω => ?_, hTg, hTind,
    fun t => gram_hasCov_of_identDistrib (hTS t) (hS.cov t)⟩,
    fun t ω => gram_symTracelessPart_transpose _, hTad,
    gram_indep_future hTad hTi, fun s t hst => ?_⟩
  · exact gram_continuous_symTracelessPart.comp (hYc ω)
  · exact gram_symTracelessPart_trace hd0 _
  · exact tendstoInL2_congr_limit (hL s t hst).1 (hTsub s t).symm
end MatrixChaos
