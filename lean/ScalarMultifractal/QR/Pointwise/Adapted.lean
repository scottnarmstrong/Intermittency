module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Spectra.Flow
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Sde.Basic
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Spectra.Brownian.Frame
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.QR.Pointwise.Continuity

/-! # The QR factors of the transposed Brownian motion on `SL(d)` (Lemma 9.2)

Source: `sections/09-thin.tex:24-34`. `Y` is a continuous version of the Brownian motion
`F = brownianSL hG` driven by `G`, and `X_t = Y_tᵗ = U_t R_t`. The full-rank event
`{det Y_t = 1 for every t}` has probability one and belongs to the augmented filtration at time `0`;
correcting `Y` off this event gives a version of determinant one for every `ω`. For such a version
`U`, `R` and `λ = log diag R` are continuous and adapted to the augmented filtration of `G`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped NNReal

namespace ScalarMultifractal.QR.Pointwise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- `F_0 = Id` almost surely. -/
theorem brownianSL_zero_ae_eq_one (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∀ᵐ ω ∂P, brownianSL hG 0 ω = 1 := by
  have he (n : ℕ) : eulerProductRight G 0 (2 ^ n) = fun _ => 1 := by
    funext ω
    simp [eulerProductRight, meshIncrement]
  refine (brownianSL_spec hG 0).1.ae_eq (L' := fun _ => 1) ⟨fun i j => memLp_const _, fun i j => ?_⟩
  simp [he]

/-- The full-rank event: almost surely `det Y_t = 1` for every `t`, and this event belongs to the
augmented filtration of `G` at time `0`, hence at every time. -/
theorem fullRankEvent (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) :
    MeasurableSet[augmentedFiltration P G hG.measurable 0] {ω | ∀ t, (Y t ω).det = 1} ∧
      P {ω | ∀ t, (Y t ω).det = 1}ᶜ = 0 := by
  have h0 : P {ω | ∀ t, (Y t ω).det = 1}ᶜ = 0 := ae_iff.1 (det_brownianSL hd hG hY)
  have he : {ω | ∀ t, (Y t ω).det = 1} =
      ⋂ n, {ω | (Y (TopologicalSpace.denseSeq ℝ≥0 n) ω).det = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h n => h _, fun h => congrFun <| (hY.2.1 ω).matrix_det.ext_on
      (TopologicalSpace.denseRange_denseSeq _) continuous_const ?_⟩
    rintro _ ⟨n, rfl⟩
    exact h n
  have hm : MeasurableSet {ω | ∀ t, (Y t ω).det = 1} := he ▸ MeasurableSet.iInter fun n =>
    (continuous_id.matrix_det.measurable.comp (hY.1 _)) (measurableSet_singleton 1)
  refine ⟨?_, h0⟩
  rw [← MeasurableSet.compl_iff]
  exact le_sup_right (a := ⨆ s ≤ (0 : ℝ≥0), MeasurableSpace.comap (G s) inferInstance) _
    (MeasurableSpace.measurableSet_generateFrom ⟨hm.compl, h0⟩)

/-- Every continuous version agrees, almost surely for all times at once, with a continuous version
which has determinant one and starts at the identity for every `ω`. -/
theorem exists_version_det_eq_one (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) :
    ∃ Y' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsContinuousVersion P Y' (brownianSL hG) ∧
      (∀ t ω, (Y' t ω).det = 1) ∧ (∀ ω, Y' 0 ω = 1) ∧ ∀ᵐ ω ∂P, ∀ t, Y' t ω = Y t ω := by
  classical
  let E : Set Ω := {ω | ∀ t, (Y t ω).det = 1} ∩ Y 0 ⁻¹' {1}
  have hE : MeasurableSet E := ((augmentedFiltration P G hG.measurable).le 0 _
    (fullRankEvent hd hG hY).1).inter (hY.1 0 (measurableSet_singleton 1))
  have hae : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [det_brownianSL hd hG hY, hY.2.2 0, brownianSL_zero_ae_eq_one hG] with ω h h0 h1
    exact ⟨h, h0.trans h1⟩
  have heq : ∀ᵐ ω ∂P, ∀ t, (if ω ∈ E then Y t ω else 1) = Y t ω :=
    hae.mono fun ω h t => ite_eq_left h
  refine ⟨fun t ω => if ω ∈ E then Y t ω else 1, ⟨fun t => (hY.1 t).ite hE measurable_const,
    fun ω => ?_, fun t => ?_⟩, fun t ω => ?_, fun ω => ?_,
    heq⟩
  · by_cases h : ω ∈ E
    · simpa only [h, ite_true] using hY.2.1 ω
    · simpa only [h, ite_false] using continuous_const
  · filter_upwards [heq, hY.2.2 t] with ω h h' using (h t).trans h'
  · by_cases h : ω ∈ E
    · simpa only [h, ite_true] using h.1 t
    · simp only [h, ite_false, det_one]
  · by_cases h : ω ∈ E
    · simp only [h, ite_true]
      exact h.2
    · simp only [h, ite_false]

/-- The orthogonal factor `U_t`, the triangular factor `R_t = U_tᵗ X_t` and the log-diagonal `λ(t)`
of `X_t = Y_tᵗ` are adapted to the augmented filtration of `G` and continuous in time. -/
theorem adapted_continuous_qr (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) (hdet : ∀ t ω, (Y t ω)ᵀ.det ≠ 0) :
    (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t]
        fun ω => qrFrame (Y t ω)ᵀ (hdet t ω)) ∧
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t]
        fun ω => (qrFrame (Y t ω)ᵀ (hdet t ω))ᵀ * (Y t ω)ᵀ) ∧
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t]
        fun ω => qrLog (Y t ω)ᵀ (hdet t ω)) ∧
      ∀ ω, (Continuous fun t => qrFrame (Y t ω)ᵀ (hdet t ω)) ∧
        (Continuous fun t => (qrFrame (Y t ω)ᵀ (hdet t ω))ᵀ * (Y t ω)ᵀ) ∧
        Continuous fun t => qrLog (Y t ω)ᵀ (hdet t ω) := by
  have hX (t : ℝ≥0) : StronglyMeasurable[augmentedFiltration P G hG.measurable t]
      fun ω => (Y t ω)ᵀ :=
    continuous_id.matrix_transpose.comp_stronglyMeasurable <|
      stronglyMeasurable_augmentedFiltration_of_ae_eq hG.measurable (hY.1 t)
        (measurable_brownianSL_augmentedFiltration hG t) (hY.2.2 t)
  have hXm (t : ℝ≥0) := measurable_of_stronglyMeasurable_matrix (hX t)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hU (t : ℝ≥0) : StronglyMeasurable[augmentedFiltration P G hG.measurable t]
      fun ω => qrFrame (Y t ω)ᵀ (hdet t ω) :=
    (@measurable_qrFrame d Ω (augmentedFiltration P G hG.measurable t) _ (hXm t)
      (hdet t)).stronglyMeasurable
  have hc (ω : Ω) : Continuous fun t => (Y t ω)ᵀ := (hY.2.1 ω).matrix_transpose
  exact ⟨hU, fun t => (continuous_fst.matrix_transpose.matrix_mul continuous_snd)
      |>.comp_stronglyMeasurable ((hU t).prodMk (hX t)),
    fun t => (@measurable_qrLog d Ω (augmentedFiltration P G hG.measurable t) _ (hXm t)
      (hdet t)).stronglyMeasurable,
    fun ω => ⟨continuous_qrFrame (hc ω) fun t => hdet t ω,
      continuous_qrFactor (hc ω) fun t => hdet t ω,
      continuous_qrLog_of_det_ne_zero (hc ω) fun t => hdet t ω⟩⟩

end ScalarMultifractal.QR.Pointwise
