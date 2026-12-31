module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Spectra.Flow
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Pair
import MatrixChaos.Spectra.Brownian.Frame
import MatrixChaos.Spectra.QR.Algebra

/-! # The law of the log-diagonal process does not depend on the frame (Lemma 9.2)

Source: `sections/09-thin.tex:24-34`. Let `V` and `V'` be left Brownian motions on `SL(d)` with
arbitrary drivers and `O` a deterministic orthogonal matrix. The processes `log diag R(V_t O)` and
`log diag R(V'_t)` have the same law: `R(V O) = R(Oᵗ V O)`, and `Oᵗ V O` is the left Brownian motion
of the conjugated driver. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped NNReal

namespace ScalarMultifractal.QR.Law

variable {d : ℕ}

/-- `qrLog` agrees on invertible matrices with a measurable function of the matrix alone. -/
theorem exists_measurable_eq_qrLog (d : ℕ) :
    ∃ g : Matrix (Fin d) (Fin d) ℝ → Fin d → ℝ, Measurable g ∧
      ∀ M (hM : M.det ≠ 0), g M = qrLog M hM := by
  classical
  let s : Set (Matrix (Fin d) (Fin d) ℝ) := {M | M.det ≠ 0}
  have hs : MeasurableSet s :=
    (continuous_id.matrix_det.measurable (measurableSet_singleton (0 : ℝ))).compl
  refine ⟨fun M => if h : M ∈ s then qrLog M h else 0, ?_, fun M hM => dite_eq_left hM⟩
  exact Measurable.dite (measurable_qrLog measurable_subtype_coe fun M : s => M.2)
    measurable_const hs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {H V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {H' V' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}

/-- The log-diagonal processes of two left Brownian motions on `SL(d)`, one of them applied to a
deterministic frame, have the same law on path space. -/
theorem identDistrib_qrLog_frame (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hH' : IsSlBrownian P' H' (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hVm' : ∀ t, Measurable (V' t))
    (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t) (hV' : ∀ t, V' t =ᵐ[P'] leftBrownian hH' 1 t)
    {O : Matrix (Fin d) (Fin d) ℝ} (hO : O ∈ orthogonalGroup (Fin d) ℝ)
    (hdet : ∀ t ω, (V t ω * O).det ≠ 0) (hdet' : ∀ t ω, (V' t ω).det ≠ 0) :
    IdentDistrib (fun ω t => qrLog (V t ω * O) (hdet t ω))
      (fun ω t => qrLog (V' t ω) (hdet' t ω)) P P' := by
  obtain ⟨g, hg, hgq⟩ := exists_measurable_eq_qrLog d
  have hOt : Oᵀ ∈ orthogonalGroup (Fin d) ℝ := transpose_mem_unitaryGroup_iff.mpr hO
  have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A * O :=
    continuous_id.matrix_mul continuous_const
  refine identDistrib_of_fdd (X := fun t ω => qrLog (V t ω * O) (hdet t ω))
    (Y := fun t ω => qrLog (V' t ω) (hdet' t ω))
    (Measurable.of_eval fun t => measurable_qrLog (hc.measurable.comp (hVm t)) _).aemeasurable
    (Measurable.of_eval fun t => measurable_qrLog (hVm' t) _).aemeasurable fun S => ?_
  let e := Fintype.equivFin S
  have h := (hH.conj hd hOt).identDistrib_leftBrownian_fdd hH' 1 fun i => (e.symm i).1
  have h' := h.comp (u := fun (f : Fin (Fintype.card S) → Matrix (Fin d) (Fin d) ℝ) (u : S) =>
    g (f (e u))) (Measurable.of_eval fun u => hg.comp (measurable_pi_apply (e u)))
  refine ((IdentDistrib.of_ae_eq h'.aemeasurable_fst ?_).symm.trans h').trans
    (IdentDistrib.of_ae_eq h'.aemeasurable_snd ?_)
  · filter_upwards [ae_all_iff.2 fun u : S => hV u.1,
      ae_all_iff.2 fun u : S => leftBrownian_conj_ae hd hH 1 u.1 hOt] with ω h₁ h₂
    funext u
    have hdu : (Oᵀ * (V u.1 ω * O)).det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero (UnitaryGroup.det_isUnit ⟨Oᵀ, hOt⟩).ne_zero (hdet u.1 ω)
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← h₂ u, ← h₁ u, transpose_transpose, Matrix.mul_assoc, hgq _ hdu,
      qrLog_orthogonal_mul hOt (hdet u.1 ω) hdu]
  · filter_upwards [ae_all_iff.2 fun u : S => hV' u.1] with ω h₁
    funext u
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← h₁ u, hgq _ (hdet' u.1 ω)]

end ScalarMultifractal.QR.Law
