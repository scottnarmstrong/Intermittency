module

public import IntermittentField.Second.Repr.Kernel
import IntermittentField.Second.Green.Curl
import SpontaneousStochasticity.Newton.Fundamental

/-! # The representation formula `∂_k v(x) = ∫ 𝖭 h` for `-Δv = h`

`sections/10-second.tex:69` (proof of Lemma 13.2(ii)). For smooth compactly supported `w` the
formula follows from the distributional divergence of the Newtonian kernel and the fact that it is
curl free; a `C¹_c` function with a continuous Laplacian is reached by mollification.
-/

public section

open MeasureTheory Homogenization WithLp Metric SpontaneousStochasticity.Newton Filter
  ContinuousLinearMap Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped Topology Convolution

namespace IntermittentField

variable {d : ℕ}

/-- A product `𝖭 a` with `a` continuous with compact support is integrable. -/
theorem sorepr_integrable_mul (hd : 0 < d) (k : Fin d) (x : Vec d) {a : Vec d → ℝ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun z => sorepr_kernel k x z * a z) volume := by
  simpa only [smul_eq_mul, mul_comm] using
    (sorepr_kernel_locallyIntegrable hd k x).integrable_smul_left_of_hasCompactSupport ha hc

/-- A product `𝖭 a` with `a` bounded, measurable and with compact support is integrable. -/
theorem sorepr_integrable_mul_of_bound (hd : 0 < d) (k : Fin d) (x : Vec d) {a : Vec d → ℝ}
    (ha : AEStronglyMeasurable a volume) {B : ℝ} (hB : ∀ z, ‖a z‖ ≤ B) (hc : HasCompactSupport a) :
    Integrable (fun z => sorepr_kernel k x z * a z) volume := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport a)
    fun z hz => subset_tsupport a fun h => hz (by simp [h])]
  exact ((sorepr_kernel_locallyIntegrable hd k x).integrableOn_isCompact hc).mul_bdd
    ha.restrict (Eventually.of_forall hB)

/-- The formula for smooth compactly supported functions. -/
private theorem sorepr_smooth (hd : 0 < d) (k : Fin d) (x : Vec d) {w : Vec d → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hc : HasCompactSupport w) :
    fderiv ℝ w x (basisVec k) = -∫ z, sorepr_kernel k x z * euclideanCoordLaplacian w z := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ Vec d := e.toHomeomorph.trans (Homeomorph.addRight x)
  set D2 : Fin d → Fin d → Vec d → ℝ := fun i j => euclideanCoordDeriv j (euclideanCoordDeriv i w)
    with hD2
  have h1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i w) := fun i =>
    contDiff_euclideanCoordDeriv hw i
  have h1c : ∀ i, HasCompactSupport (euclideanCoordDeriv i w) := fun i =>
    hasCompactSupport_euclideanCoordDeriv hc i
  have h2 : ∀ i j, Continuous (D2 i j) := fun i j =>
    (contDiff_euclideanCoordDeriv (h1 i) j).continuous
  have h2c : ∀ i j, HasCompactSupport (D2 i j) := fun i j =>
    hasCompactSupport_euclideanCoordDeriv (h1c i) j
  let φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i u => euclideanCoordDeriv i w (ofLp u + x)
  have hφ : ∀ i, ContDiff ℝ 1 (φ i) := fun i =>
    ((h1 i).of_le (by norm_cast)).comp (e.toContinuousLinearMap.contDiff.add contDiff_const)
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i => (h1c i).comp_homeomorph h
  have hφd : ∀ i u v, fderiv ℝ (φ i) u v =
      fderiv ℝ (euclideanCoordDeriv i w) (ofLp u + x) (ofLp v) := fun i u v => by
    have hg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) => ofLp u + x)
        e.toContinuousLinearMap u := e.toContinuousLinearMap.hasFDerivAt.add_const x
    have := (((h1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).comp u hg
    exact congrFun (congrArg DFunLike.coe this.fderiv) v
  -- the kernel in the coordinates of `Vec d`
  have htr : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, ∫ u, F u = ∫ z : Vec d, F (toLp 2 (z - x)) := by
    intro F
    rw [integral_sub_right_eq_self (fun z : Vec d => F (toLp 2 z)) x]
    exact ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding F).symm
  have hN : ∀ (i : Fin d) (z : Vec d), sorepr_kernel i x z = (newtonSphereArea d)⁻¹ *
      ((‖(toLp 2 (z - x) : EuclideanSpace ℝ (Fin d))‖ ^ d)⁻¹ * (z i - x i)) := fun i z => rfl
  -- curl free
  have hcurl : ∀ i, ∫ z, sorepr_kernel k x z * D2 i i z = ∫ z, sorepr_kernel i x z * D2 k i z := by
    intro i
    have key := sgcurl_kernel hd k i (hφ i) (hφc i)
    rw [htr] at key
    have : ∫ z, (sorepr_kernel k x z * D2 i i z - sorepr_kernel i x z * D2 k i z) = 0 := by
      rw [← mul_zero (newtonSphereArea d)⁻¹, ← key, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have hz : ofLp (toLp 2 (z - x)) + x = z := sub_add_cancel z x
      have hs : ∀ j : Fin d, ofLp (EuclideanSpace.single j (1 : ℝ)) = basisVec j := fun j => by
        ext l; simp [basisVec, Pi.single_apply]
      have hsym : D2 i k z = D2 k i z := by
        simp only [hD2]
        exact congrFun (euclideanCoordSecondDeriv_comm_fun hw i k) z
      simp only [hN, hφd, hz, hs]
      change _ = (newtonSphereArea d)⁻¹ * ((‖(toLp 2 (z - x) : EuclideanSpace ℝ (Fin d))‖ ^ d)⁻¹ *
        ((z k - x k) * D2 i i z - (z i - x i) * D2 i k z))
      rw [hsym]
      ring
    rw [integral_sub (sorepr_integrable_mul hd k x (h2 i i) (h2c i i))
      (sorepr_integrable_mul hd i x (h2 k i) (h2c k i))] at this
    linarith
  -- divergence of the kernel
  have hdiv := newton_kernel_distributional_divergence hd (hφ k) (hφc k) 0
  simp only [sub_zero] at hdiv
  rw [htr] at hdiv
  have h0 : φ k 0 = fderiv ℝ w x (basisVec k) := by
    change euclideanCoordDeriv k w (0 + x) = _
    rw [zero_add]
    rfl
  have h3 : ∫ z, ∑ i, sorepr_kernel i x z * D2 k i z = -φ k 0 := by
    rw [← hdiv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hz : ofLp (toLp 2 (z - x)) + x = z := sub_add_cancel z x
    have hK : ofLp (newtonKernel (toLp 2 (z - x))) = ∑ i, sorepr_kernel i x z • basisVec i := by
      ext l
      simp [sorepr_kernel, basisVec, Finset.sum_apply, Pi.single_apply]
    simp only [hφd, hz, hK, map_sum, map_smul, smul_eq_mul]
    rfl
  rw [← neg_neg (fderiv ℝ w x _), ← h0, ← h3]
  congr 1
  symm
  have hlap : ∀ z, euclideanCoordLaplacian w z = ∑ i, D2 i i z := fun z => rfl
  simp only [hlap, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => sorepr_integrable_mul hd k x (h2 i i) (h2c i i),
    integral_finsetSum _ fun i _ => sorepr_integrable_mul hd i x (h2 k i) (h2c k i)]
  exact Finset.sum_congr rfl fun i _ => hcurl i

/-- **The representation formula.** If `v ∈ C¹_c` and `-Δv = h` weakly with `h` bounded and
measurable with compact support, then `∂_k v(x) = ∫ (∂_kΓ)(x - w) h(w) dw`. -/
theorem sorepr_repr_of_bound (hd : 0 < d) (k : Fin d) (x : Vec d) {v h : Vec d → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hh : AEStronglyMeasurable h volume) {B : ℝ}
    (hB : ∀ z, ‖h z‖ ≤ B) (hhc : HasCompactSupport h)
    (heq : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, v z * euclideanCoordLaplacian φ z = -∫ z, h z * φ z) :
    fderiv ℝ v x (basisVec k) = ∫ z, sorepr_kernel k x z * h z := by
  let ρ : ℕ → ContDiffBump (0 : Vec d) := fun n =>
    ⟨1 / (n + 2), 1 / (n + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set r : ℕ → Vec d → ℝ := fun n => (ρ n).normed volume with hr
  have hrC : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (r n) := fun n => (ρ n).contDiff_normed
  have hrc : ∀ n, HasCompactSupport (r n) := fun n => (ρ n).hasCompactSupport_normed
  have hri : ∀ n, LocallyIntegrable (r n) volume := fun n => (hrC n).continuous.locallyIntegrable
  set w : ℕ → Vec d → ℝ := fun n => r n ⋆[lsmul ℝ ℝ, volume] v with hw
  have hwC : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n) := fun n =>
    (hrc n).contDiff_convolution_left (lsmul ℝ ℝ) (hrC n) hv.continuous.locallyIntegrable
  have hwc : ∀ n, HasCompactSupport (w n) := fun n => (hrc n).convolution (lsmul ℝ ℝ) hvc
  have hlap : ∀ n A, euclideanCoordLaplacian (w n) A = -(r n ⋆[lsmul ℝ ℝ, volume] h) A := by
    intro n A
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => r n (A - y)) :=
      (hrC n).comp (contDiff_const.sub contDiff_id)
    have hψc : HasCompactSupport (fun y : Vec d => r n (A - y)) := by
      show HasCompactSupport (r n ∘ Homeomorph.subLeft A)
      exact (hrc n).comp_homeomorph (Homeomorph.subLeft A)
    have e := heq _ hψ hψc
    rw [show w n = r n ⋆[lsmul ℝ ℝ, volume] v from rfl,
      euclideanCoordLaplacian_convolution_left (hrc n) (hrC n) hv.continuous.locallyIntegrable,
      convolution_def, convolution_def,
      ← integral_sub_left_eq_self
        (fun t => (lsmul ℝ ℝ (euclideanCoordLaplacian (r n) t)) (v (A - t)))
        volume A,
      ← integral_sub_left_eq_self (fun t => (lsmul ℝ ℝ (r n t)) (h (A - t))) volume A]
    simp only [lsmul_apply, smul_eq_mul, sub_sub_cancel]
    simp only [euclideanCoordLaplacian_comp_const_sub (hrC n)] at e
    simp only [mul_comm (euclideanCoordLaplacian _ _), mul_comm (r n _)]
    exact e
  have hhi : LocallyIntegrable h volume :=
    (memLp_top_of_bound hh B (Eventually.of_forall hB)).locallyIntegrable le_top
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hρ
    (Eventually.of_forall fun n => by
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (n + 2))
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hhi
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound : ∀ n z, ‖(r n ⋆[lsmul ℝ ℝ, volume] h) z‖ ≤
      (cthickening 1 (tsupport h)).indicator (fun _ => B) z := by
    intro n z
    by_cases hz : z ∈ cthickening 1 (tsupport h)
    · rw [Set.indicator_of_mem hz, convolution_def]
      refine (norm_integral_le_of_norm_le ((ρ n).integrable_normed.mul_const B)
        (Eventually.of_forall fun t => ?_)).trans_eq ?_
      · rw [lsmul_apply, norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hB _) ((ρ n).nonneg_normed t)
      · rw [integral_mul_const, (ρ n).integral_normed, one_mul]
    · rw [Set.indicator_of_notMem hz, convolution_def, integral_eq_zero_of_ae, norm_zero]
      refine Eventually.of_forall fun t => ?_
      change r n t • h (z - t) = 0
      by_cases ht : r n t = 0
      · rw [ht, zero_smul]
      rw [image_eq_zero_of_notMem_tsupport (f := h) fun hm => hz ?_, smul_zero]
      have ht1 : t ∈ ball (0 : Vec d) (ρ n).rOut := (ρ n).support_normed_eq (μ := volume) ▸ ht
      refine mem_cthickening_of_dist_le z (z - t) 1 _ hm ?_
      rw [dist_eq_norm, sub_sub_cancel]
      refine (mem_ball_zero_iff.1 ht1).le.trans ?_
      change 1 / ((n : ℝ) + 1) ≤ 1
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hlim : Tendsto (fun n => ∫ z, sorepr_kernel k x z * (r n ⋆[lsmul ℝ ℝ, volume] h) z) atTop
      (𝓝 (∫ z, sorepr_kernel k x z * h z)) := by
    have hS : IsCompact (cthickening 1 (tsupport h)) := hhc.isCompact.cthickening
    refine tendsto_integral_of_dominated_convergence
      (fun z => (cthickening 1 (tsupport h)).indicator (fun z => ‖sorepr_kernel k x z‖ * B) z)
      (fun n => (sorepr_kernel_locallyIntegrable hd k x).aestronglyMeasurable.mul
        ((hrc n).continuous_convolution_left (lsmul ℝ ℝ) (hrC n).continuous
          hhi).aestronglyMeasurable) ?_ (fun n => Eventually.of_forall fun z => ?_)
      (hae.mono fun z hz => ?_)
    · rw [integrable_indicator_iff hS.measurableSet]
      exact (((sorepr_kernel_locallyIntegrable hd k x).integrableOn_isCompact hS).norm).mul_const B
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hbound n z) (norm_nonneg _)).trans_eq ?_
      by_cases hz : z ∈ cthickening 1 (tsupport h) <;> simp [hz]
    · exact hz.const_mul _
  have hder : ∀ n, fderiv ℝ (w n) x (basisVec k) =
      (r n ⋆[lsmul ℝ ℝ, volume] fun z => fderiv ℝ v z (basisVec k)) x := by
    intro n
    rw [show w n = r n ⋆[lsmul ℝ ℝ, volume] v from rfl,
      (hvc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (hri n) hv x).fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ) (hri n) (hvc.fderiv ℝ)
        (hv.continuous_fderiv one_ne_zero)]
  have hlim' : Tendsto (fun n => fderiv ℝ (w n) x (basisVec k)) atTop
      (𝓝 (fderiv ℝ v x (basisVec k))) := by
    simp only [hder]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hρ
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  refine tendsto_nhds_unique hlim' (hlim.congr fun n => ?_)
  rw [sorepr_smooth hd k x (hwC n) (hwc n), ← integral_neg]
  simp only [hlap, mul_neg, neg_neg]

/-- **The representation formula.** If `v ∈ C¹_c` and `-Δv = h` weakly with `h` continuous with
compact support, then `∂_k v(x) = ∫ (∂_kΓ)(x - w) h(w) dw`. -/
theorem sorepr_repr (hd : 0 < d) (k : Fin d) (x : Vec d) {v h : Vec d → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hh : Continuous h) (hhc : HasCompactSupport h)
    (heq : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, v z * euclideanCoordLaplacian φ z = -∫ z, h z * φ z) :
    fderiv ℝ v x (basisVec k) = ∫ z, sorepr_kernel k x z * h z := by
  obtain ⟨B, hB⟩ := hh.bounded_above_of_compact_support hhc
  exact sorepr_repr_of_bound hd k x hv hvc hh.aestronglyMeasurable hB hhc heq

end IntermittentField
