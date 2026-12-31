module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Spectra.Flow
public import ScalarMultifractal.Frozen.Defs.qrDrift
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Transpose
import MatrixChaos.Spectra.Brownian.Marginals
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.QR.Law.Frame
import ScalarMultifractal.QR.Law.Increment
import ScalarMultifractal.QR.Law.Marginals
import ScalarMultifractal.QR.Pointwise.Adapted

/-! # The law of the log-diagonal process (Lemma 9.2)

Source: `sections/09-thin.tex:24-34`. For the Brownian motion `F` on `SL(d)` and `F_tᵗ = U_t R_t`,
`λ(t) = log diag R_t` is a Brownian motion in `Π = {∑ z_i = 0}` with drift `ℓ` and covariance
`k P_Π`, `k = d / ((d - 1)(d + 2))`, relative to the augmented filtration of the driver. The source
uses Itô's formula and Lévy's characterization; here the law follows from the stationary independent
increments and the Gaussian law at fixed times. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped NNReal

namespace ScalarMultifractal.QR.Law

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 9.2, the law. Let `Y` be a continuous version of `F = brownianSL hG` with `det Y_t = 1`
and `Y_0 = 1` for every `ω` (`Pointwise.exists_version_det_eq_one`), and let `λ(t)` be the
log-diagonal of the triangular factor of `Y_tᵗ`. Then `λ` is a Brownian motion with drift `ℓ` and
covariance `k P_Π`; it starts at `0`, is continuous with values in `Π`, and is adapted to the
augmented filtration of `G`; for every `s`, the process `λ(s + ·) - λ(s)` is independent of that
filtration at time `s` and is again a Brownian motion with drift `ℓ` and covariance `k P_Π`. -/
theorem isDriftedBrownian_qrLog (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (hY : IsContinuousVersion P Y (brownianSL hG)) (hdet : ∀ t ω, (Y t ω).det = 1)
    (h0 : ∀ ω, Y 0 ω = 1) :
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
      (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * projSumZero d (Pi.single j 1) i
    let L : ℝ≥0 → Ω → Fin d → ℝ := fun t ω =>
      qrLog (Y t ω)ᵀ (by rw [det_transpose, hdet]; exact one_ne_zero)
    IsDriftedBrownian L (ScalarMultifractal.qrDrift d hd) S P ∧
      (∀ ω, L 0 ω = 0) ∧ (∀ t ω, L t ω ∈ sumZero d) ∧ (∀ ω, Continuous fun t => L t ω) ∧
      (∀ t, Measurable[augmentedFiltration P G hG.measurable t] (L t)) ∧
      ∀ s : ℝ≥0,
        Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) => L (s + u) ω - L s ω) inferInstance)
          (augmentedFiltration P G hG.measurable s) P ∧
        IsDriftedBrownian (fun u ω => L (s + u) ω - L s ω)
          (ScalarMultifractal.qrDrift d hd) S P := by
  intro S L
  have hne (t : ℝ≥0) (ω : Ω) : (Y t ω)ᵀ.det ≠ 0 := by
    rw [det_transpose, hdet]
    exact one_ne_zero
  have hGt := hG.transpose hd
  have hinc (s : ℝ≥0) := identDistrib_indep_qrLog_increment hd hG hY hne s
  have hlaw := hasGaussianLaw_qrLog hd hGt (V := fun t ω => (Y t ω)ᵀ)
    (fun t => continuous_id.matrix_transpose.measurable.comp (hY.1 t))
    (fun t => ((hY.2.2 t).fun_comp transpose).trans (hG.transpose_brownianSL_ae_eq hGt t)) hne
  obtain ⟨-, -, hadapt, hcont⟩ := Pointwise.adapted_continuous_qr hG hY hne
  have hLc (ω : Ω) : Continuous fun t => L t ω := (hcont ω).2.2
  have hLB : IsDriftedBrownian L (ScalarMultifractal.qrDrift d hd) S P := by
    refine isDriftedBrownian_of_gaussianMarginals (𝓕 := augmentedFiltration P G hG.measurable)
      (fun t => (hadapt t).measurable) (fun s t hst => ?_) (fun s t hst => ?_) (ae_of_all _ hLc)
      (fun t => (hlaw t).1) (fun t => (hlaw t).2.1) fun t => (hlaw t).2.2
    · have h := indep_of_indep_of_le_left (hinc s).2 (((measurable_pi_apply (t - s)).comp
        (comap_measurable fun ω (u : ℝ≥0) => L (s + u) ω - L s ω)).comap_le)
      simpa only [Function.comp_def, add_tsub_cancel_of_le hst] using h
    · have h : IdentDistrib (fun ω => L (s + (t - s)) ω - L s ω) (L (t - s)) P P :=
        (hinc s).1.comp (measurable_pi_apply (t - s))
      rwa [add_tsub_cancel_of_le hst] at h
  refine ⟨hLB, fun ω => ?_, fun t ω => ?_, hLc, fun t => (hadapt t).measurable,
    fun s => ⟨(hinc s).2, ?_⟩⟩
  · obtain ⟨g, -, hg⟩ := exists_measurable_eq_qrLog d
    have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ) * 1).det ≠ 0 := by simp
    funext i
    have h := qrLog_eq_log_diagonal (one_mem (orthogonalGroup (Fin d) ℝ)) blockTriangular_one
      (fun i => by simp) h1 i
    change qrLog (Y 0 ω)ᵀ (hne 0 ω) i = 0
    rw [← hg _ (hne 0 ω), h0, transpose_one, ← Matrix.mul_one (1 : Matrix (Fin d) (Fin d) ℝ),
      hg _ h1, h, one_apply_eq, Real.log_one]
  · exact qrLog_mem_sumZero _ _ (by rw [det_transpose, hdet, abs_one])
  · exact isDriftedBrownian_of_identDistrib_process (hinc s).1.symm hLB
      (ae_of_all _ fun ω =>
        ((hLc ω).comp (continuous_const.add continuous_id)).sub continuous_const)

end ScalarMultifractal.QR.Law
