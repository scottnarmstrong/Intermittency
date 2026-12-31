module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Spectra.Flow
public import ScalarMultifractal.Frozen.Defs.qrDrift
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.exists_isSepNoise
import MatrixChaos.Frozen.exists_satisfiesK2
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Spectra.Brownian.JointLaw
import MatrixChaos.Spectra.Version.SmoothCont
import ScalarMultifractal.QR.Law.Frame
import ScalarMultifractal.QR.Law.Norms

/-! # The fixed-time law of the log-diagonal (Lemma 9.2)

Source: `sections/09-thin.tex:24-34`. *Matrix multiplicative chaos*
(`MatrixChaos.hasGaussianLaw_qrLog_detOneFlow`) gives the Gaussian law, mean and covariance of the
log-diagonal for the flow of a multiplicative noise at a point. That flow is a left Brownian motion
on `SL(d)`, so its log-diagonal has the law of the one of any left Brownian motion with the same
parameters. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped NNReal

namespace ScalarMultifractal.QR.Law

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- At a fixed time `t` the log-diagonal of a left Brownian motion on `SL(d)` with parameters
`1/2, 1/2` is a Gaussian vector with mean `t ℓ` and covariance `t k P_Π`. -/
theorem hasGaussianLaw_qrLog (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t)
    (hdet : ∀ t ω, (V t ω).det ≠ 0) (t : ℝ≥0) :
    HasGaussianLaw (fun ω => qrLog (V t ω) (hdet t ω)) P ∧
      (∀ i, ∫ ω, qrLog (V t ω) (hdet t ω) i ∂P = t * ScalarMultifractal.qrDrift d hd i) ∧
      ∀ i j, cov[fun ω => qrLog (V t ω) (hdet t ω) i, fun ω => qrLog (V t ω) (hdet t ω) j; P] =
        t * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * projSumZero d (Pi.single j 1) i) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hne : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := fun h => h2.ne' (congrArg Prod.fst h)
  obtain ⟨k₀, φ, hk₀, -⟩ := exists_satisfiesK2 (d := d) hd one_pos
  have hk := SatisfiesK2.satisfiesK1 hd hk₀
  have hk1 : k₀ 0 = 1 := by
    rw [hk₀.2.2.2.2.2.2 0]
    simpa only [sub_zero, one_mul, pow_two] using hk₀.2.2.2.2.2.1
  obtain ⟨Ω', _, P', X, _, hX⟩ := exists_isSepNoise hd h2.le h2.le hk₀
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd h2.le h2.le hne hk₀ hX 1
  obtain ⟨hG, hsep⟩ := sepChaos_eq_leftBrownian hd h2.le h2.le hne hk hk1 hX 1 0
  have hflow (u : ℝ≥0) (ω : Ω') : detOneFlow (1 / 2) (1 / 2) 1 E' u ω 0 = E' u ω 0 := by
    simp only [detOneFlow, tensorH, sub_self, mul_zero, zero_mul, zero_div, Real.exp_zero, one_smul]
  have hdV (u : ℝ≥0) (ω : Ω) : (V u ω * 1).det ≠ 0 := by
    rw [Matrix.mul_one]
    exact hdet u ω
  have hid := (identDistrib_qrLog_frame hd hH hG hVm
    (V' := fun u ω => detOneFlow (1 / 2) (1 / 2) 1 E' u ω 0)
    (fun u => by
      simp only [hflow]
      exact (hE'.1.2.2.1 u).comp (measurable_id.prodMk measurable_const))
    hV (fun u => by
      simp only [hflow]
      exact hsep u ▸ hE'.1.2.2.2 u 0)
    (one_mem _) hdV fun u ω => detOneFlow_det_ne_zero hE' u ω 0).comp (measurable_pi_apply t)
  have he : ((fun z : ℝ≥0 → Fin d → ℝ => z t) ∘ fun ω u => qrLog (V u ω * 1) (hdV u ω)) =
      fun ω => qrLog (V t ω) (hdet t ω) := by
    funext ω
    obtain ⟨g, -, hg⟩ := exists_measurable_eq_qrLog d
    change qrLog (V t ω * 1) (hdV t ω) = _
    rw [← hg _ (hdV t ω), ← hg _ (hdet t ω), Matrix.mul_one]
  change IdentDistrib ((fun z : ℝ≥0 → Fin d → ℝ => z t) ∘ _) _ P P' at hid
  rw [he] at hid
  obtain ⟨hL, hm, hc⟩ := hasGaussianLaw_qrLog_detOneFlow hd h2 h2.le hk hk1 hE' 0 t
  rw [qrDrift_energyExponent_half hd] at hm
  rw [spectraK_energyExponent_half hd] at hc
  have hm' (i : Fin d) : ∫ ω, qrLog (V t ω) (hdet t ω) i ∂P =
      t * ScalarMultifractal.qrDrift d hd i :=
    (hid.comp (measurable_pi_apply i)).integral_eq.trans (hm i)
  refine ⟨⟨hid.aemeasurable_fst, hid.map_eq ▸ hL.isGaussian_map⟩, hm', fun i j => ?_⟩
  rw [← hc i j]
  simp only [covariance, hm, hm']
  exact (hid.comp (((measurable_pi_apply i).sub_const (t * ScalarMultifractal.qrDrift d hd i)).mul
    ((measurable_pi_apply j).sub_const (t * ScalarMultifractal.qrDrift d hd j)))).integral_eq

end ScalarMultifractal.QR.Law
