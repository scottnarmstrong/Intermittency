module

public import IntermittentField.Second.Green.Mollify

/-! # A function with a continuous weak gradient is `C¹`

`sections/10-second.tex:69`. If `w` is locally integrable in an open set `V` and its weak gradient `g` is
continuous, then on every ball whose closed enlargement lies in `V`, `w` agrees a.e. with a `C¹` function
whose gradient is `g`. The mollifications `v_n = K_n ⋆ w` have gradient `K_n ⋆ g`, which converges uniformly
(`sgmol_uniform`); and `v_n` converges a.e. to `w`, so Mathlib's theorems on uniform limits of differentiable
functions apply.
-/

public section

open MeasureTheory Metric Homogenization Algsuperdiff.Section4.Provider.ExcessDecay.Schauder Topology Filter
open scoped Convolution

namespace IntermittentField

variable {d : ℕ}

/-- The operator norm of a functional on `Vec d` is at most the sum of its values on the basis. -/
private theorem sgc1_opNorm_le (ℓ : Vec d →L[ℝ] ℝ) : ‖ℓ‖ ≤ ∑ k, |ℓ (basisVec k)| := by
  refine ℓ.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have hx : x = ∑ k, x k • basisVec k := by ext l; simp [basisVec, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [map_smul, norm_smul, mul_comm, Real.norm_eq_abs (ℓ _)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x k) (abs_nonneg _)

/-- The gradient of the mollification of `w` is the mollification of the weak gradient `g`. -/
private theorem sgc1_grad {V : Set (Vec d)} (hV : IsOpen V) {w : Vec d → ℝ} {g : Fin d → Vec d → ℝ}
    (hw : LocallyIntegrable (V.indicator w) volume)
    (hweak : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V → ∀ k,
      ∫ x in V, w x * euclideanCoordDeriv k φ x = -∫ x in V, g k x * φ x)
    {x₀ : Vec d} {r δ : ℝ} (hδ : 0 < δ) (hK : closedBall x₀ (r + δ) ⊆ V) (n : ℕ) {x : Vec d}
    (hx : x ∈ ball x₀ r) (k : Fin d) :
    euclideanCoordDeriv k (((weylBump (d := d) hδ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        V.indicator w) x =
      (((weylBump (d := d) hδ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (closedBall x₀ (r + δ)).indicator (g k)) x := by
  set K := (weylBump (d := d) hδ n).normed volume with hKdef
  have hKd : ContDiff ℝ (⊤ : ℕ∞) K := (weylBump (d := d) hδ n).contDiff_normed (n := (⊤ : ℕ∞))
  have hKs : HasCompactSupport K := (weylBump (d := d) hδ n).hasCompactSupport_normed
  have hKsupp : ∀ y, K (x - y) ≠ 0 → y ∈ closedBall x₀ (r + δ) := fun y hy => by
    have h1 := tsupport_weylBump_normed_subset hδ n (subset_tsupport _ hy)
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 := weylBump_rOut_le (d := d) hδ n
    have h3 : dist x x₀ < r := mem_ball.1 hx
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ r + δ := by rw [dist_eq_norm] at h3; linarith
  rw [euclideanCoordDeriv_convolution_left hKs hKd hw k, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_mul_indicator_const_sub_eq_setIntegral hV.measurableSet x _ w,
    integral_mul_indicator_const_sub_eq_setIntegral measurableSet_closedBall x K (g k)]
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => K (x - y)) := hKd.comp (contDiff_const.sub contDiff_id)
  have hφs : HasCompactSupport (fun y : Vec d => K (x - y)) := by
    show HasCompactSupport (K ∘ Homeomorph.subLeft x)
    simpa [Function.comp_def] using hKs.comp_homeomorph (Homeomorph.subLeft x)
  have hφt : tsupport (fun y : Vec d => K (x - y)) ⊆ V := by
    exact (closure_minimal (fun y hy => hKsupp y hy) isClosed_closedBall).trans hK
  have h := hweak _ hφ hφs hφt k
  simp only [euclideanCoordDeriv_comp_const_sub hKd, mul_neg, integral_neg, neg_inj] at h
  rw [h]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hK fun y hy => ?_
  by_contra hne
  exact hy.2 (hKsupp y fun h0 => hne (by rw [h0, mul_zero]))

/-- **A locally integrable function with continuous weak gradient is `C¹`.** -/
theorem sgc1_rep [NeZero d] {V : Set (Vec d)} (hV : IsOpen V) {w : Vec d → ℝ} {g : Fin d → Vec d → ℝ}
    (hw : LocallyIntegrable (V.indicator w) volume) (hg : ∀ k, ContinuousOn (g k) V)
    (hweak : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V → ∀ k,
      ∫ x in V, w x * euclideanCoordDeriv k φ x = -∫ x in V, g k x * φ x)
    {x₀ : Vec d} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hK : closedBall x₀ (r + δ) ⊆ V) :
    ∃ h : Vec d → ℝ, ContDiffOn ℝ 1 h (ball x₀ r) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball x₀ r → h x = w x) ∧
      ∀ x ∈ ball x₀ r, ∀ k, euclideanCoordDeriv k h x = g k x := by
  classical
  set Kn : ℕ → Vec d → ℝ := fun n => (weylBump (d := d) hδ n).normed volume with hKn
  have hKd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Kn n) := fun n =>
    (weylBump (d := d) hδ n).contDiff_normed (n := (⊤ : ℕ∞))
  have hKs : ∀ n, HasCompactSupport (Kn n) := fun n => (weylBump (d := d) hδ n).hasCompactSupport_normed
  set v : ℕ → Vec d → ℝ := fun n => Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V.indicator w with hv
  have hvd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n =>
    HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (hKs n) (hKd n) hw
  have hvdiff : ∀ n x, HasFDerivAt (v n) (fderiv ℝ (v n) x) x := fun n x =>
    (((hvd n).differentiable (by simp)) x).hasFDerivAt
  -- uniform convergence of the coordinate derivatives
  have hunif : ∀ k, TendstoUniformlyOn (fun n x => euclideanCoordDeriv k (v n) x) (g k) atTop (ball x₀ r) :=
    fun k => (sgmol_uniform hδ ((hg k).mono hK)).congr (Filter.Eventually.of_forall fun n x hx =>
      (sgc1_grad hV hw hweak hδ hK n hx k).symm)
  -- the limit gradient
  let G : Vec d → Vec d →L[ℝ] ℝ := fun x => ∑ k, g k x • (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)
  have hG : ∀ x k, G x (basisVec k) = g k x := fun x k => by
    simp [G, basisVec, Pi.single_apply]
  have hfun : TendstoUniformlyOn (fun n x => fderiv ℝ (v n) x) G atTop (ball x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε' : 0 < ε / (d + 1) := by positivity
    have hk : ∀ k, ∀ᶠ n in atTop, ∀ x ∈ ball x₀ r, dist (g k x) (euclideanCoordDeriv k (v n) x) < ε / (d + 1) :=
      fun k => (Metric.tendstoUniformlyOn_iff.1 (hunif k)) _ hε'
    filter_upwards [Filter.eventually_all.2 hk] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    refine (sgc1_opNorm_le _).trans_lt ?_
    calc ∑ k, |(fderiv ℝ (v n) x - G x) (basisVec k)| < ∑ _k : Fin d, ε / (d + 1) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
          rw [sub_apply, hG, ← Real.dist_eq, dist_comm]
          exact hn k x hx
      _ = d * (ε / (d + 1)) := by simp
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- a point where the mollifications converge
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (fun n : ℕ => v n x) atTop (𝓝 (V.indicator w x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      (tendsto_weylBump_rOut hδ)
      (Filter.Eventually.of_forall (weylBump_rOut_le_two_mul_rIn hδ)) hw
  have hne : (volume.restrict (ball x₀ r) : Measure (Vec d)) ≠ 0 := by
    simpa [Measure.restrict_eq_zero] using (measure_ball_pos volume x₀ hr).ne'
  have : (ae (volume.restrict (ball x₀ r) : Measure (Vec d))).NeBot := ae_neBot.2 hne
  obtain ⟨y₀, hy₀, hy₀mem⟩ := ((ae_restrict_of_ae hae).and (ae_restrict_mem (measurableSet_ball (x := x₀) (ε := r)))).exists
  have hcauchy : ∀ x ∈ ball x₀ r, CauchySeq (fun n => v n x) := fun x hx =>
    cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_ball (convex_ball x₀ r).isPreconnected
      hfun.uniformCauchySeqOn (fun n y _ => hvdiff n y) hy₀mem hx hy₀.cauchySeq
  let h : Vec d → ℝ := fun x => limUnder atTop (fun n => v n x)
  have hlim : ∀ x ∈ ball x₀ r, Tendsto (fun n => v n x) atTop (𝓝 (h x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x hx))
  have hderiv : ∀ x ∈ ball x₀ r, HasFDerivAt h (G x) x := fun x hx =>
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hfun (fun n y _ => hvdiff n y) hlim hx
  have hGc : ContinuousOn G (ball x₀ r) := by
    refine continuousOn_finsetSum _ fun k _ => ((hg k).mono ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))).trans hK)).smul continuousOn_const
  refine ⟨h, ?_, ?_, fun x hx k => ?_⟩
  · have h1 := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := h) isOpen_ball).2
      ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hGc.congr fun x hx => (hderiv x hx).fderiv)⟩
    simpa using h1
  · filter_upwards [hae] with x hx hxb
    have hxV : x ∈ V := hK ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hxb)
    rw [Set.indicator_of_mem hxV] at hx
    exact tendsto_nhds_unique (hlim x hxb) hx
  · change fderiv ℝ h x (basisVec k) = g k x
    rw [(hderiv x hx).fderiv, hG]

end IntermittentField
