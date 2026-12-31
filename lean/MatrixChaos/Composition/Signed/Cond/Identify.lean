module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Signed.Cond.Ibp
import MatrixChaos.Composition.Signed.Cond.Measurable
import MatrixChaos.Composition.Signed.Cond.Pairing
import MatrixChaos.Composition.Signed.Cond.Smooth

/-! # `⟨𝖯_τ Φ, E_s⟩ = -∫ Y_s · (𝖯_τ div Φ)` almost surely

`sections/07-pf-composition.tex:28` (last sentence): the absolute convergence of the double
integrals holds almost surely, since `E|Y_s(y)| ≤ |y| + a` and `E|E_s(y)|_F ≤ K`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Almost surely, `⟨𝖯_σ Φ, E_s⟩ = -∑_j ∫ Y_s(y)_j (𝖯_σ (div Φ)_j)(y) dy`. -/
theorem ae_funPairing_gaussSmooth_compE (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0)
    {Φ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j))
    (hc : ∀ i j, HasCompactSupport (Φ i j)) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∀ᵐ ω ∂P, funPairing (fun y => Matrix.of fun i j => gaussSmooth (Φ i j) σ y)
        (compE φ 0 s ω) =
      -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
        gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace) σ y := by
  obtain ⟨a, ha, hY⟩ := exists_integral_norm_compInvFlow_le hd hQ hW hγ hφ s
  obtain ⟨K, hK⟩ := exists_integral_frobNorm_compE_le hd hQ hW hγ hφ s
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => frobNorm_nonneg _).trans (hK 0).2
  have hJ1 : ∀ j, ∀ᵐ ω ∂P, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (jacobian (fun z i => Φ i j z) (p.1 + σ • p.2)).trace * compInvFlow φ 0 s ω p.1 j)
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    intro j
    obtain ⟨hgc, hgs⟩ := continuous_hasCompactSupport_trace_jacobian hΦ hc j
    obtain ⟨B, R, hB, hR⟩ := exists_bound_of_hasCompactSupport hgc hgs
    have hm : Measurable (Function.uncurry fun ω y => compInvFlow φ 0 s ω y j) :=
      ((EuclideanSpace.proj j).continuous.measurable.comp
        (measurable_prod_compInvFlow hd hQ hW hφ (continuous_const (y := γ)) s)).mono
        (sup_le_sup (MeasurableSpace.comap_mono (backFlow_compSigma_le hW 0 s)) le_rfl) le_rfl
    refine ae_integrable_prod_gaussSmooth (U := fun ω y => compInvFlow φ 0 s ω y j) hm
      (fun y => integrable_compInvFlow_apply hd hQ hW hγ hφ s y j) (a := a) (fun y => ?_) hgc hB hR
      hσ le_rfl
    exact (integral_mono (integrable_compInvFlow_apply hd hQ hW hγ hφ s y j).norm (hY y).1
      fun ω => PiLp.norm_apply_le _ _).trans (hY y).2
  have hJ2 : ∀ i j, ∀ᵐ ω ∂P, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Φ i j (p.1 + σ • p.2) * (compE φ 0 s ω p.1 i j))
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    intro i j
    obtain ⟨B, R, hB, hR⟩ := exists_bound_of_hasCompactSupport (hΦ i j).continuous (hc i j)
    have hm := measurable_prod_compE hd hQ hW hφ (continuous_const (y := γ)) s i j
    have hfm : Measurable (frobNorm (d := d)) := by
      simpa using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable
    have hUi : ∀ y, Integrable (fun ω => compE φ 0 s ω y i j) P := fun y =>
      (hK y).1.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun ω => abs_apply_le_frobNorm _ _ _)
    refine ae_integrable_prod_gaussSmooth (U := fun ω y => compE φ 0 s ω y i j) hm hUi (a := K)
      (fun y => ?_) (hΦ i j).continuous hB hR hσ le_rfl
    refine ((integral_mono (hUi y).norm (hK y).1 fun ω => abs_apply_le_frobNorm _ _ _).trans
      (hK y).2).trans ?_
    linarith [norm_nonneg y]
  filter_upwards [ae_all_iff.2 hJ1, ae_all_iff.2 fun i => ae_all_iff.2 (hJ2 i)] with ω h1 h2
  exact funPairing_gaussSmooth_eq (contDiff_compInvFlow hφ s ω) hΦ hc h1 h2

end MatrixChaos
