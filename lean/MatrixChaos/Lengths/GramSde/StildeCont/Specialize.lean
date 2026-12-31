module

public import MatrixChaos.Lengths.GramSde.StildeCont.Main
public import MatrixChaos.Lengths.GramSde.StildeCont.Polar
public import MatrixChaos.Lengths.GramSde.Eq.Sym
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Lengths.GramSde.StildeCont.PolarCont
import MatrixChaos.Lengths.GramSde.Eq.ProductRule
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The Brownian motion `S̃` of Proposition `p.bm.gram` for `O = gramPolar 𝐇`

For `G` a Brownian motion on `sl(d)`, `𝐒 = (G + Gᵗ)/2` and `Y` a continuous version of `𝐇`, the
matrices `O_t = gramPolar Y_t = e^{-κt/2} Y_t P_t^{-1/2}` are orthogonal, adapted and continuous
(`det Y_t ≠ 0` for all `t` almost surely), `O_t P_t^{1/2} = e^{-κt/2} Y_t`, and the process
`S̃ = ∫ Oᵗ d𝐒 O` of `gram_exists_brownian` is a Brownian motion on `𝔭` with the clauses of
`exists_gramEquation_leftBrownian` (`sections/06-pf-brownian.tex:47`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal MatrixOrder

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- **The Brownian motion `S̃`** with `O = gramPolar Y`, and the identity `O P^{1/2} = e^{-κt/2} Y`. -/
theorem gram_exists_brownian_gram (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ}
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∃ T : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsSlBrownian P T σS2 0 ∧
      (∀ t ω, (T t ω)ᵀ = T t ω) ∧
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (T t)) ∧
      (∀ t, Indep (⨆ s, MeasurableSpace.comap (fun ω => T (t + s) ω - T t ω) inferInstance)
        (augmentedFiltration P G hG.measurable t) P) ∧
      (∀ s t, s ≤ t →
        TendstoInL2 P (fun n : ℕ => fun ω => stochSum 0 (gramSym G)
          (fun u ω => (gramPolar (Y u ω))ᵀ) (fun u ω => gramPolar (Y u ω)) s t (2 ^ n) ω)
          atTop (fun ω => T t ω - T s ω)) ∧
      (∀ᵐ ω ∂P, Continuous fun t => gramPolar (Y t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, gramPolar (Y t ω) *
          CFC.sqrt (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) =
        Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t) / 2) • Y t ω := by
  have hS := isSlBrownian_gramSym hG
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hdet : ∀ᵐ ω ∂P, ∀ t, (Y t ω).det ≠ 0 := by
    have := Brownian.ae_forall_det_of_continuousVersion hY
      (f := fun t : ℝ≥0 => Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2)) (by fun_prop)
      fun t => Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1
    filter_upwards [this] with ω h t
    rw [h t]
    exact (Real.exp_pos _).ne'
  -- the hypotheses of `gram_exists_brownian`
  have hsym (A : Matrix (Fin d) (Fin d) ℝ) :
      ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ) := by
    simp only [transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hSa (t : ℝ≥0) : Measurable[augmentedFiltration P G hG.measurable t] (gramSym G t) := by
    have h := gram_measurable_augmented hG (le_refl t)
    have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (1 / 2 : ℝ) • (A + Aᵀ) := by fun_prop
    have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
    exact hc.measurable.comp h
  have hind (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => gramSym G t ω - gramSym G s ω) inferInstance)
        (augmentedFiltration P G hG.measurable s) P := by
    obtain ⟨u, rfl⟩ := exists_add_of_le hst
    refine indep_of_indep_of_le_left (hG.indep_shift s) ((le_iSup (fun u : ℝ≥0 =>
      MeasurableSpace.comap (fun ω => G (s + u) ω - G s ω) inferInstance) u).trans' ?_)
    have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (1 / 2 : ℝ) • (A + Aᵀ) := by fun_prop
    have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
    refine Measurable.comap_le ?_
    have := hc.measurable.comp (comap_measurable (fun ω => G (s + u) ω - G s ω))
    convert this using 2 with ω
    simp only [gramSym, Function.comp_apply, ← smul_sub, transpose_sub]
    abel_nf
  have hOc : ∀ᵐ ω ∂P, Continuous fun t => gramPolar (Y t ω) := by
    filter_upwards [hdet] with ω h
    exact continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t => Y t ω) (gramPolar_continuousAt (h t))
        (hY.2.1 ω).continuousAt
  have h𝓕 (t : ℝ≥0) (N : Set Ω) (hN : MeasurableSet N) (h0 : P N = 0) :
      MeasurableSet[augmentedFiltration P G hG.measurable t] N :=
    le_sup_right (a := ⨆ s ≤ t, MeasurableSpace.comap (G s) inferInstance) _
      (MeasurableSpace.measurableSet_generateFrom ⟨hN, h0⟩)
  obtain ⟨T, hT, hTs, hTa, hTf, hTl⟩ := gram_exists_brownian hd hS (fun t ω => hsym _) hSa hind
    (fun t ω => gramPolar_orth _) (fun t => gramPolar_measurable (gram_adapted_version hG β hY t))
    hOc h𝓕
  refine ⟨T, hT, hTs, fun t => ?_, hTf, hTl, hOc, ?_⟩
  · have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
    exact (hTa t).stronglyMeasurable
  · filter_upwards [hdet] with ω h t
    rw [gramPolar_mul_sqrt (h t) (Real.exp_pos _).le, ← Real.exp_half]
end MatrixChaos
