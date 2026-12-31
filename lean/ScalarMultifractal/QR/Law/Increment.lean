module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Spectra.Flow
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Law.Transpose
import MatrixChaos.Brownian.Sde.Basic
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Lengths.Mart.IndependentObservable
import MatrixChaos.Spectra.Brownian.Frame
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.QR.Law.Frame
import ScalarMultifractal.QR.Pointwise.Adapted

/-! # Stationary independent increments of the log-diagonal (Lemma 9.2)

Source: `sections/09-thin.tex:24-34`. With `X_t = F_tᵗ = U_t R_t` and `Φ_u = F_s⁻¹ F_{s+u}`,
`λ(s + u) - λ(s) = log diag R(Φ_uᵗ U_s)`. The process `Φ` is independent of the past at time `s` and
is again a Brownian motion on `SL(d)`; the law of `log diag R(Φ_uᵗ O)` does not depend on the
orthogonal matrix `O`. Hence the increments after `s` are independent of the past and have the law
of `λ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped NNReal

namespace ScalarMultifractal.QR.Law

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The transposed restarted flow `Φ_uᵗ = (Y_s⁻¹ Y_{s+u})ᵗ` is a version of the transposed Brownian
motion of the shifted driver, and is independent of the past at time `s`. -/
private theorem restart_transpose (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) (hdet : ∀ t ω, (Y t ω)ᵀ.det ≠ 0) (s : ℝ≥0) :
    let B := fun ω (u : ℝ≥0) => ((Y s ω)⁻¹ * Y (s + u) ω)ᵀ
    Measurable B ∧ (∀ u, (fun ω => B ω u) =ᵐ[P] fun ω => (brownianSL (hG.shift s) u ω)ᵀ) ∧
      Indep (MeasurableSpace.comap B inferInstance)
        (augmentedFiltration P G hG.measurable s) P := by
  intro B
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hu (t : ℝ≥0) (ω : Ω) : IsUnit (Y t ω).det :=
    isUnit_iff_ne_zero.2 (det_transpose (Y t ω) ▸ hdet t ω)
  have htr : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => Aᵀ :=
    continuous_id.matrix_transpose.measurable
  have hmul : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      p.1 * p.2 := (continuous_fst.matrix_mul continuous_snd).measurable
  have hinv : Measurable fun ω => (Y s ω)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact ((continuous_id.matrix_det.measurable.comp (hY.1 s)).inv).smul
      (continuous_id.matrix_adjugate.measurable.comp (hY.1 s))
  have hBu (u : ℝ≥0) : Measurable fun ω => B ω u :=
    htr.comp (hmul.comp (hinv.prodMk (hY.1 (s + u))))
  have hB (u : ℝ≥0) : (fun ω => B ω u) =ᵐ[P] fun ω => (brownianSL (hG.shift s) u ω)ᵀ := by
    filter_upwards [(brownianSL_restart hd hG u s).1, hY.2.2 s, hY.2.2 (s + u)] with ω h h₁ h₂
    simp only [B]
    rw [h₂, h, ← h₁, nonsing_inv_mul_cancel_left _ _ (hu s ω)]
  refine ⟨Measurable.of_eval hBu, hB, ?_⟩
  have hle : (⨆ u, MeasurableSpace.comap (brownianSL (hG.shift s) u) inferInstance) ≤ mΩ :=
    iSup_le fun u => (brownianSL (hG.shift s) u).measurable.comap_le
  refine indep_of_indep_of_le_left
    (Indep.sup_nullSets (brownianSL_restart hd hG 0 s).2.symm).symm ?_
  rw [MeasurableSpace.comap_process_pi]
  exact iSup_le fun u => (measurable_sup_nullSets_of_ae_eq hle (hBu u)
    (htr.comp (Measurable.of_comap_le (le_iSup (fun u =>
      MeasurableSpace.comap (brownianSL (hG.shift s) u) inferInstance) u))) (hB u)).comap_le

/-- The increments of the log-diagonal process `λ` after time `s` have the law of `λ` on path space
and are independent of the augmented past of the driver at time `s`. -/
theorem identDistrib_indep_qrLog_increment (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) (hdet : ∀ t ω, (Y t ω)ᵀ.det ≠ 0) (s : ℝ≥0) :
    let L := fun (t : ℝ≥0) ω => qrLog (Y t ω)ᵀ (hdet t ω)
    IdentDistrib (fun ω (u : ℝ≥0) => L (s + u) ω - L s ω) (fun ω u => L u ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) => L (s + u) ω - L s ω) inferInstance)
        (augmentedFiltration P G hG.measurable s) P := by
  intro L
  obtain ⟨hBm, hB, hind⟩ := restart_transpose hd hG hY hdet s
  let B := fun ω (u : ℝ≥0) => ((Y s ω)⁻¹ * Y (s + u) ω)ᵀ
  change Measurable B at hBm
  let 𝓕 := augmentedFiltration P G hG.measurable
  obtain ⟨g, hg, hgq⟩ := exists_measurable_eq_qrLog d
  let O (ω : Ω) := qrFrame (Y s ω)ᵀ (hdet s ω)
  have hO (ω : Ω) : O ω ∈ orthogonalGroup (Fin d) ℝ := qrFrame_mem_orthogonalGroup _ _
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hOm : Measurable[𝓕 s] O :=
    measurable_of_stronglyMeasurable_matrix ((Pointwise.adapted_continuous_qr hG hY hdet).1 s)
  have hBdet (ω : Ω) (u : ℝ≥0) : (B ω u).det ≠ 0 := by
    simp only [B]
    rw [transpose_mul, det_mul, transpose_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (hdet _ ω) (inv_ne_zero (hdet s ω))
  have hdetO {A Q : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
      (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) : (A * Q).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero hA (UnitaryGroup.det_isUnit ⟨Q, hQ⟩).ne_zero
  let f (p : Ω × (ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)) (u : ℝ≥0) := g (p.2 u * O p.1)
  have hmul : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      p.1 * p.2 := (continuous_fst.matrix_mul continuous_snd).measurable
  have hf : @Measurable _ _ (@Prod.instMeasurableSpace _ _ (𝓕 s) _) _ f := by
    let _ : MeasurableSpace Ω := 𝓕 s
    refine Measurable.of_eval fun u => hg.comp ?_
    have h₁ : Measurable fun p : Ω × (ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) => p.2 u :=
      (measurable_pi_apply u).comp measurable_snd
    have h₂ : Measurable fun p : Ω × (ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) => O p.1 :=
      hOm.comp measurable_fst
    exact hmul.comp (h₁.prodMk h₂)
  have hGt := hG.transpose hd
  have hSt := (hG.shift s).transpose hd
  have hYt (t : ℝ≥0) : Measurable fun ω => (Y t ω)ᵀ :=
    continuous_id.matrix_transpose.measurable.comp (hY.1 t)
  have hsec (ω₀ : Ω) := identDistrib_qrLog_frame hd hSt hGt
    (V := fun u ω => B ω u) (V' := fun t ω => (Y t ω)ᵀ)
    (fun u => (measurable_pi_apply u).comp hBm) hYt
    (fun u => (hB u).trans ((hG.shift s).transpose_brownianSL_ae_eq hSt u))
    (fun t => ((hY.2.2 t).fun_comp transpose).trans (hG.transpose_brownianSL_ae_eq hGt t))
    (hO ω₀) (fun u ω => hdetO (hBdet ω u) (hO ω₀)) hdet
  have hLaw (ω₀ : Ω) : HasLaw (fun a => f (ω₀, a)) (P.map fun ω u => L u ω) (P.map B) := by
    have hm : Measurable fun a => f (ω₀, a) := hf.comp (measurable_const.prodMk measurable_id)
    refine ⟨hm.aemeasurable, (Measure.map_map hm hBm).trans (Eq.trans ?_ (hsec ω₀).map_eq)⟩
    congr 1
    funext ω u
    exact hgq _ (hdetO (hBdet ω u) (hO ω₀))
  have h := Lengths.hasLaw_indep_of_sections (𝓕.le s) hBm hind hf (ae_of_all _ hLaw)
  have heq : (fun ω (u : ℝ≥0) => L (s + u) ω - L s ω) = fun ω => f (ω, B ω) := by
    funext ω u
    have hBY : B ω u * (Y s ω)ᵀ = (Y (s + u) ω)ᵀ := by
      simp only [B]
      rw [← transpose_mul, mul_nonsing_inv_cancel_left _ _
        (isUnit_iff_ne_zero.2 (det_transpose (Y s ω) ▸ hdet s ω))]
    have hq := qrLog_mul (B ω u) (Y s ω)ᵀ (hBdet ω u) (hdet s ω)
    change qrLog (Y (s + u) ω)ᵀ (hdet (s + u) ω) - qrLog (Y s ω)ᵀ (hdet s ω) = g (B ω u * O ω)
    rw [← hgq, hBY] at hq
    rw [← hgq _ (hdet (s + u) ω), hq, add_sub_cancel_right, hgq _ (hdetO (hBdet ω u) (hO ω))]
  rw [heq]
  exact ⟨⟨h.1.aemeasurable,
    (Measurable.of_eval fun t => measurable_qrLog (hYt t) _).aemeasurable, h.1.map_eq⟩, h.2⟩

end ScalarMultifractal.QR.Law
