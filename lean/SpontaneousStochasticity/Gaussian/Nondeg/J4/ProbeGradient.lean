module

public import SpontaneousStochasticity.Gaussian.Nondeg.J4.Coordinates
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Gaussian.Field.Tests
import SpontaneousStochasticity.Gaussian.Law.Realization

/-!
# Horizontal gradients of Gaussian entry probes

Differentiating a translated entry probe gives the negative coordinate
derivative of its test function. In the first-chaos isometry these coordinates
are spatial convolution derivatives.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Filter
open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open scoped ContDiff Convolution Topology InnerProductSpace

noncomputable section

variable {d : ℕ} {psi : Vec d → ℝ} {h : Vec d → ℝ}

@[expose] def j4_probePartial (h : Vec d → ℝ) (i : Fin d) : Vec d → ℝ :=
  fun x => fderiv ℝ h x (basisVec i)

theorem j4_probePartial_smooth (hs : ContDiff ℝ ∞ h) (i : Fin d) :
    ContDiff ℝ ∞ (j4_probePartial h i) :=
  (hs.fderiv_right (by simp)).clm_apply contDiff_const

theorem j4_probePartial_compact (hc : HasCompactSupport h) (i : Fin d) :
    HasCompactSupport (j4_probePartial h i) :=
  (hc.fderiv ℝ).mono fun _ hx hzero => hx (by simp [j4_probePartial, hzero])

private theorem j4_hasFDerivAt_shiftedProbeTest (hpsi : IsShellProfile d psi)
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (i : Fin d) :
    HasDerivAt
      (fun t : ℝ => gaussianProfileProbeTest hpsi (fun y => h (y - t • basisVec i)))
      (-gaussianProfileProbeTest hpsi (j4_probePartial h i)) 0 := by
  let f := profileTranslateLp hpsi
  let g : Vec d → ℝ := fun x => h (-x)
  let L : GaussianSpatialL2 d →L[ℝ] ℝ →L[ℝ] GaussianSpatialL2 d :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hg : ContDiff ℝ ∞ g := hs.comp contDiff_neg
  have hgK : HasCompactSupport g := by
    simpa only [g, neg_one_smul] using hc.comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)
  have hf : LocallyIntegrable f volume :=
    (contDiff_profileTranslateLp hpsi).continuous.locallyIntegrable
  have hD := hgK.hasFDerivAt_convolution_right L hf (hg.of_le (by simp)) (0 : Vec d)
  let e := basisVec i
  have hline : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const e
  rw [← zero_smul ℝ e] at hD
  have ht := hD.comp_hasDerivAt 0 hline
  rw [zero_smul] at ht
  have hfun (t : ℝ) : (f ⋆[L, volume] g) (t • e) =
      gaussianProfileProbeTest hpsi (fun y => h (y - t • e)) := by
    simp only [gaussianProfileProbeTest, convolution_def, L, g, f, neg_sub,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  have hval : ((f ⋆[L.precompR (Vec d), volume] fderiv ℝ g) 0) e =
      -gaussianProfileProbeTest hpsi (j4_probePartial h i) := by
    rw [convolution_precompR_apply L hf (hgK.fderiv ℝ) (hg.continuous_fderiv (by simp)),
      convolution_def, gaussianProfileProbeTest, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    have hg' : fderiv ℝ g (0 - y) e = -(fderiv ℝ h y e) := by
      have hD' : HasFDerivAt h (fderiv ℝ h y) (-(-y)) := by
        simpa only [neg_neg] using
          (hs.differentiable (by simp) y).hasFDerivAt
      have hneg : HasFDerivAt (fun x : Vec d => -x) (-(ContinuousLinearMap.id ℝ _)) (-y) :=
        (hasFDerivAt_id (-y)).neg
      have he := (hD'.comp (-y) hneg).fderiv
      rw [zero_sub]
      exact congrArg (fun A : Vec d →L[ℝ] ℝ => A e) he |>.trans
        (by simp only [ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply, map_neg])
    rw [hg']
    simp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      j4_probePartial, neg_smul]
    rfl
  simpa only [one_smul, hfun, hval, Function.comp_def] using ht

private def j4_entryTestLinear (l k : Fin d) : GaussianSpatialL2 d →ₗ[ℝ] GaussianNoiseL2 d where
  toFun := gaussianNoiseEntryTest l k
  map_add' f g := by
    ext ⟨i, j, r⟩
    change gaussianNoiseEntryTest l k (f + g) (i, j, r) =
      (gaussianNoiseEntryTest l k f + gaussianNoiseEntryTest l k g) (i, j, r)
    rw [lp.coeFn_add, Pi.add_apply]
    simp only [gaussianNoiseEntryTest_apply, inner_add_right]
    split <;> simp
  map_smul' c f := by
    ext ⟨i, j, r⟩
    change gaussianNoiseEntryTest l k (c • f) (i, j, r) =
      (c • gaussianNoiseEntryTest l k f) (i, j, r)
    rw [lp.coeFn_smul, Pi.smul_apply]
    simp only [gaussianNoiseEntryTest_apply, real_inner_smul_right]
    split <;> simp

private def j4_matrixTestCLM (l k : Fin d) : GaussianSpatialL2 d →L[ℝ] GaussianNoiseL2 d :=
  LinearMap.mkContinuous
    ((1 / Real.sqrt 2 : ℝ) • (j4_entryTestLinear l k - j4_entryTestLinear k l)) 1 (by
      intro f
      change ‖matrixNoiseTest l k f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matrixNoiseTest]
      by_cases h : l = k
      · subst k
        simpa only [true_and, ite_true, sub_self, zero_mul] using (real_inner_self_nonneg (x := f))
      · simp only [h, Ne.symm h, and_self, ite_false, ite_true, sub_zero, one_mul, le_refl])

private theorem j4_probeOrbit_deriv (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (l k i : Fin d) (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    letI := gaussianChaos_invariant hpsi gamma a
    HasDerivAt
      (fun t : ℝ => koopman (t • basisVec i)
        (gaussianChaosEntry hpsi gamma a l k (IsProbeR.of_smooth hs hc)))
      (-gaussianChaosEntry hpsi gamma a l k
        (IsProbeR.of_smooth (j4_probePartial_smooth hs i) (j4_probePartial_compact hc i))) 0 := by
  let := gaussianChaos_invariant hpsi gamma a
  let hp := IsProbeR.of_smooth hs hc
  let hpd := IsProbeR.of_smooth (j4_probePartial_smooth hs i) (j4_probePartial_compact hc i)
  let S := firstChaos hpsi gamma a
  let E (t : ℝ) : S := ⟨gaussianChaosEntry hpsi gamma a l k
    (gaussianChaos_probe_sub (t • basisVec i) hs hp).2,
    gaussianChaosEntry_mem_firstChaos hpsi gamma a l k
      (gaussianChaos_probe_sub (t • basisVec i) hs hp).1 _⟩
  let D : S := ⟨gaussianChaosEntry hpsi gamma a l k hpd,
    gaussianChaosEntry_mem_firstChaos hpsi gamma a l k (j4_probePartial_smooth hs i) hpd⟩
  let I := chaosIsometry hpsi gamma a
  let L := a • (gaussianNoiseSpatialIsometry d).toContinuousLinearMap.comp (j4_matrixTestCLM l k)
  have hL (f : GaussianSpatialL2 d) : L f = a • chaosSpatialTest l k f := by
    change a • gaussianNoiseSpatialIsometry d (matrixNoiseTest l k f) = _
    congr 1
    rw [matrixNoiseTest, map_smul, map_sub]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (1 / Real.sqrt 2)
        (gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest l k f) -
          gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest k l f)),
      Lp.coeFn_sub (gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest l k f))
        (gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest k l f)),
      ae_gaussianNoiseSpatialIsometry_entry l k f, ae_gaussianNoiseSpatialIsometry_entry k l f,
      ae_chaosSpatialTest l k f] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, h₅]
    rfl
  have hE (t : ℝ) : I (E t) =
      L (gaussianProfileProbeTest hpsi (fun y => h (y - t • basisVec i))) := by
    rw [hL]
    exact chaosIsometry_entry hpsi gamma a l k (gaussianChaos_probe_sub (t • basisVec i) hs hp).1 _
  have hD : I D = L (gaussianProfileProbeTest hpsi (j4_probePartial h i)) := by
    rw [hL]
    exact chaosIsometry_entry hpsi gamma a l k (j4_probePartial_smooth hs i) hpd
  have ht : HasDerivAt (fun t => I (E t)) (I (-D)) 0 := by
    simpa only [hE, map_neg, hD, Function.comp_def] using
      L.hasFDerivAt.comp_hasDerivAt 0 (j4_hasFDerivAt_shiftedProbeTest hpsi hs hc i)
  have ht' : HasDerivAt E (-D) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at ht ⊢
    apply (I.isometry.isEmbedding.tendsto_nhds_iff).2
    simpa only [Function.comp_def, map_smul, map_sub] using ht
  have hbase (t : ℝ) : ((E t : S) : Lp ℝ 2 _) =
      koopman (t • basisVec i) (gaussianChaosEntry hpsi gamma a l k hp) :=
    (koopman_gaussianChaosEntry hpsi gamma a _ l k hp _).symm
  have hder := S.subtypeL.hasFDerivAt.comp_hasDerivAt 0 ht'
  simp only [Function.comp_def, Submodule.subtypeL_apply, hbase, Submodule.coe_neg] at hder
  exact hder

/-- The horizontal gradient of a smooth compactly supported entry test. -/
theorem j4_hasHorizontalGradient_entry (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (l k : Fin d) (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    letI := gaussianChaos_invariant hpsi gamma a
    HasHorizontalGradient (gaussianChaosEntry hpsi gamma a l k (IsProbeR.of_smooth hs hc))
      (j4_vectorOfCoords fun i => -gaussianChaosEntry hpsi gamma a l k
        (IsProbeR.of_smooth (j4_probePartial_smooth hs i) (j4_probePartial_compact hc i))) := by
  let := gaussianChaos_invariant hpsi gamma a
  intro i
  rw [j4_coord_vectorOfCoords]
  exact j4_probeOrbit_deriv hpsi gamma a l k i hs hc

private theorem j4_norm_profileTranslate (hpsi : IsShellProfile d psi) (y : Vec d) :
    ‖profileTranslateLp hpsi y‖ = ‖profileTranslateLp hpsi 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq, inner_profileTranslateLp_eq_profileAutocorr, sub_self]

private theorem j4_integrable_probePairing (hpsi : IsShellProfile d psi) (hh : Integrable h)
    (v : GaussianSpatialL2 d) :
    Integrable (fun z : Vec d × Vec d => h z.1 * (psi (z.1 - z.2) * v z.2))
      ((volume : Measure (Vec d)).prod volume) := by
  let f := fun z : Vec d × Vec d => h z.1 * (psi (z.1 - z.2) * v z.2)
  have hm : AEStronglyMeasurable f ((volume : Measure (Vec d)).prod volume) :=
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hpsi.smooth.continuous.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).aestronglyMeasurable)
  apply (integrable_prod_iff hm).2
  have hi (y : Vec d) : Integrable (fun x => psi (y - x) * v x) := by
    refine (L2.integrable_inner (𝕜 := ℝ) v (profileTranslateLp hpsi y)).congr ?_
    filter_upwards [profileTranslateLp_coeFn hpsi y] with x hx
    change profileTranslateLp hpsi y x * v x = _
    rw [hx]
  refine ⟨Eventually.of_forall fun y => (hi y).const_mul (h y), ?_⟩
  apply Integrable.mono' (hh.norm.mul_const (‖profileTranslateLp hpsi 0‖ * ‖v‖))
    (hm.norm.integral_prod_right')
  filter_upwards with y
  let u := profileTranslateLp hpsi y
  let U := (Lp.memLp u).norm.toLp (fun x => ‖u x‖)
  let V := (Lp.memLp v).norm.toLp (fun x => ‖v x‖)
  have hn (w : GaussianSpatialL2 d) :
      ‖(Lp.memLp w).norm.toLp (fun x => ‖w x‖)‖ = ‖w‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable w), Lp.norm_def]
  have hinner : ∫ x, ‖psi (y - x) * v x‖ = ⟪V, U⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [profileTranslateLp_coeFn hpsi y, (Lp.memLp u).norm.coeFn_toLp,
      (Lp.memLp v).norm.coeFn_toLp] with x hx hu hv
    change ‖psi (y - x) * v x‖ = U x * V x
    rw [hu, hv, norm_mul]
    change ‖psi (y - x)‖ * ‖v x‖ = ‖profileTranslateLp hpsi y x‖ * ‖v x‖
    rw [hx]
  have hh' : 0 ≤ ∫ x, ‖f (y, x)‖ := integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_of_nonneg hh']
  simp_rw [f, norm_mul (h y), integral_const_mul]
  rw [hinner]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [U, V, hn, u, j4_norm_profileTranslate, mul_comm] using real_inner_le_norm V U)
    (norm_nonneg _)

private theorem j4_profileProbeTest_eq (hpsi : IsShellProfile d psi)
    (hs : Continuous h) (hc : HasCompactSupport h) (u : GaussianSpatialL2 d)
    (hu : u =ᵐ[volume] fun x => ∫ y, h y * psi (y - x)) :
    gaussianProfileProbeTest hpsi h = u := by
  apply ext_inner_left ℝ
  intro v
  change (innerSL ℝ v) (∫ y, h y • profileTranslateLp hpsi y) = _
  rw [← (innerSL ℝ v).integral_comp_comm (integrable_gaussianProfileProbeTest hpsi hs hc)]
  change (∫ y, ⟪v, h y • profileTranslateLp hpsi y⟫_ℝ) = ⟪v, u⟫_ℝ
  have hinner (y : Vec d) :
      ⟪v, h y • profileTranslateLp hpsi y⟫_ℝ =
        ∫ x, h y * (psi (y - x) * v x) := by
    rw [real_inner_smul_right, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [profileTranslateLp_coeFn hpsi y] with x hx
    change h y * (profileTranslateLp hpsi y x * v x) = _
    rw [hx]
  simp_rw [hinner]
  rw [integral_integral_swap (j4_integrable_probePairing hpsi
    (hs.integrable_of_hasCompactSupport hc) v), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  change (∫ y, h y * (psi (y - x) * v x)) = u x * v x
  simp_rw [← mul_assoc, integral_mul_const, hx]

private theorem j4_fderiv_profileConvolution (hpsi : IsShellProfile d psi)
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (x : Vec d) (i : Fin d) :
    fderiv ℝ ((fun y => psi (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x (basisVec i) =
      ∫ y, j4_probePartial h i y * psi (y - x) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let g : Vec d → ℝ := fun y => psi (-y)
  have hgc : HasCompactSupport g := by
    simpa only [g, neg_one_smul] using (hasCompactSupport_shellProfile hpsi).comp_smul
      (show (-1 : ℝ) ≠ 0 by norm_num)
  have hg : LocallyIntegrable g volume :=
    ((hpsi.smooth.continuous.comp continuous_neg).integrable_of_hasCompactSupport hgc).locallyIntegrable
  change fderiv ℝ (g ⋆[L, volume] h) x (basisVec i) = _
  rw [(hc.hasFDerivAt_convolution_right L hg (hs.of_le (by simp)) x).fderiv,
    convolution_precompR_apply L hg (hc.fderiv ℝ) (hs.continuous_fderiv (by simp))]
  change (g ⋆[L, volume] j4_probePartial h i) x = _
  rw [← convolution_flip, convolution_def]
  simp only [g, neg_sub, L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

/-- The spatial profile test of the differentiated probe is the corresponding
coordinate of the gradient of the reflected-profile convolution. -/
theorem j4_profilePartial_eq_coord (hpsi : IsShellProfile d psi)
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (G : EuclideanProjection.SpatialVectorL2 d)
    (hG : G =ᵐ[volume] fun x => HilbertVec.ofVec (fun i =>
      fderiv ℝ ((fun y => psi (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x (basisVec i)))
    (i : Fin d) :
    gaussianProfileProbeTest hpsi (j4_probePartial h i) = vectorL2Coord i G := by
  refine j4_profileProbeTest_eq hpsi (j4_probePartial_smooth hs i).continuous
    (j4_probePartial_compact hc i) _ ?_
  filter_upwards [j4_ae_vectorCoord i G, hG] with x hx hg
  rw [hx, hg]
  exact j4_fderiv_profileConvolution hpsi hs hc x i


end

end SpontaneousStochasticity.Gaussian
