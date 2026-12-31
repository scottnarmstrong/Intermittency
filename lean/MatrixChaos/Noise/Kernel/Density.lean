module

public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Noise.Kernel.Super
import MatrixChaos.Noise.Kernel.Profile
import MatrixChaos.Separable.KernelEst.K2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! # The measures `ν_u` of Lemma 10.1, Step 1, for `γ ≥ d`

For a (K2) kernel with `κ₀ = 1` and `γ ≥ d`, the masses of the measures `ν_u` with density
`noiseDensity k₀ γ u` are bounded for `u ≥ 1`, `∫ g dν_u → c_{γ,k₀} g(0)` for bounded continuous
`g` (`10-pf-noise.tex:22-25`), and `c_{γ,k₀} ∈ (0, ∞)`. The case `γ > d` is in `Super`; here is
the case `γ = d`, in polar coordinates with `r = e^{-uτ}`. Radiality of `k₀` is not needed: for
`γ = d` the constant is the integral over the sphere, as in `noiseConst`. -/

public section

open MeasureTheory Measure Filter Topology Set
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}

/-! ## The case `γ = d` -/

/-- Integration in polar coordinates. -/
private theorem integral_eq_integral_toSphere [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) :
    ∫ x, f x = ∫ θ, (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (r • θ.1))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hmp := measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  rw [finrank_euclideanSpace_fin] at hmp
  have hemb := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  set F := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) =>
    f (p.2.1 • p.1.1) with hF
  have hcomp : (F ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)))
      = fun x => f x.1 := by
    funext x
    have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [hF, smul_smul, hx]
  have hint : Integrable F ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
      (volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb hemb, hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1
      hf.integrableOn
  calc ∫ x, f x = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), f x.1
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, F p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
          (volumeIoiPow (d - 1))) := by
        rw [← hmp.integral_comp hemb]
        exact integral_congr_ae (.of_forall fun x => (congrFun hcomp x).symm)
    _ = _ := by
        rw [integral_prod F hint]
        refine integral_congr_ae (.of_forall fun θ => ?_)
        simp only [volumeIoiPow, ENNReal.ofReal, hF]
        rw [integral_withDensity_eq_integral_smul (by fun_prop),
          ← integral_subtype_comap measurableSet_Ioi]
        refine integral_congr_ae (.of_forall fun r => ?_)
        simp [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.out.le _)]

/-- The substitution `r = e^{-uτ}`. -/
private theorem integral_Ioi_eq_integral_exp {u : ℝ} (hu : 0 < u) (f : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), f r = u * ∫ τ, Real.exp (-(u * τ)) * f (Real.exp (-(u * τ))) := by
  have h := integral_comp_mul_left (fun x => Real.exp x * f (Real.exp x)) (-u)
  simp only [neg_mul, smul_eq_mul, inv_neg, abs_neg, abs_inv, abs_of_pos hu] at h
  rw [h, mul_inv_cancel_left₀ hu.ne']
  simpa only [smul_eq_mul] using (integral_comp_exp f).symm

/-- The weight in the variables `θ`, `τ`, where `z = e^{-uτ} θ`. -/
private noncomputable def critWeight (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ≥0)
    (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  Real.exp (-(u * τ)) ^ d *
    (Real.exp (d * kernelK k₀ u (Real.exp (-(u * τ)) • θ) 0) - 1)

/-- The dominating function of `critWeight`. -/
private noncomputable def critBound : ℝ → ℝ :=
  (Ioi 0).indicator fun τ => min 1 (Real.exp (1 - τ))

private theorem integrable_critBound : Integrable critBound := by
  refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
  have hexp : IntegrableOn (fun τ => Real.exp 1 * Real.exp (-τ)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hexp.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun τ => ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (Real.exp_pos _).le), ← Real.exp_add,
    ← sub_eq_add_neg]
  exact min_le_right _ _

private theorem continuous_critWeight (h : SatisfiesK2 k₀ 1 φ) (u : ℝ≥0) :
    Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ =>
      critWeight k₀ u p.1.1 p.2 := by
  have hK : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ =>
      kernelK k₀ u (Real.exp (-(u * p.2)) • p.1.1) 0 :=
    (continuous_kernelK_zero h).comp (f := fun p : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ => (u, Real.exp (-(u * p.2)) • p.1.1)) (by fun_prop)
  unfold critWeight
  fun_prop

private theorem critWeight_eq (u : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    critWeight k₀ u θ τ
      = Real.exp (d * (kernelK k₀ u (Real.exp (-(u * τ)) • θ) 0 - u * τ))
        - Real.exp (-(d * (u * τ))) := by
  rw [critWeight, ← Real.exp_nat_mul, mul_sub, mul_one, ← Real.exp_add, mul_neg]
  congr 2
  ring

private theorem critWeight_eq_zero (h : SatisfiesK2 k₀ 1 φ) (u : ℝ≥0)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) {τ : ℝ} (hτ : τ ≤ 0) :
    critWeight k₀ u θ τ = 0 := by
  rw [critWeight, Separable.kernelK_eq_zero_of_satisfiesK2 h u]
  · simp
  rw [sub_zero, norm_smul, hθ, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos u.coe_nonneg hτ))

private theorem critWeight_nonneg (h : SatisfiesK2 k₀ 1 φ) (u : ℝ≥0)
    (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : 0 ≤ critWeight k₀ u θ τ :=
  mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (sub_nonneg.2 (Real.one_le_exp
    (mul_nonneg (Nat.cast_nonneg d) (Separable.kernelK_mem_Icc_of_satisfiesK2 h u _ 0).1)))

/-- For `0 ≤ uτ ≤ u` the kernel at `e^{-uτ} θ` is that of the scale `uτ`. -/
private theorem kernelK_crit (h : SatisfiesK2 k₀ 1 φ) {u a : ℝ≥0} (hau : a ≤ u)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) :
    kernelK k₀ u (Real.exp (-a) • θ) 0 = a - ∫ v in (0 : ℝ)..a, (1 - k₀ (Real.exp (-v) • θ)) := by
  rw [Separable.kernelK_eq_of_satisfiesK2 h hau, kernelK_exp_neg_smul h]
  rw [sub_zero, norm_smul, hθ, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem norm_critWeight_le (h : SatisfiesK2 k₀ 1 φ) (hd : 1 ≤ d) {u : ℝ≥0} (hu : 1 ≤ u)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) (τ : ℝ) :
    ‖critWeight k₀ u θ τ‖ ≤ critBound τ := by
  rw [Real.norm_of_nonneg (critWeight_nonneg h u θ τ)]
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [critWeight_eq_zero h u hθ hτ, critBound, indicator_of_notMem (notMem_Ioi.2 hτ)]
  rw [critBound, indicator_of_mem (mem_Ioi.2 hτ), critWeight_eq]
  refine (sub_le_self _ (Real.exp_pos _).le).trans ?_
  set z := Real.exp (-(u * τ)) • θ with hz
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hKu : kernelK k₀ u z 0 ≤ u := by
    simpa using (Separable.kernelK_mem_Icc_of_satisfiesK2 h u z 0).2
  have hK : kernelK k₀ u z 0 ≤ u * τ := by
    rcases le_total τ 1 with h1 | h1
    · set a : ℝ≥0 := u * ⟨τ, hτ.le⟩ with ha
      have haτ : (a : ℝ) = u * τ := rfl
      have hau : a ≤ u := mul_le_of_le_one_right' (by exact_mod_cast h1)
      have hza : z = Real.exp (-a) • θ := by rw [hz, haτ]
      rw [hza, kernelK_crit h hau hθ, ← haτ]
      exact sub_le_self _ (intervalIntegral.integral_nonneg a.coe_nonneg fun v _ =>
        sub_nonneg.2 (k2_le_one h _))
    · exact hKu.trans (le_mul_of_one_le_right u.coe_nonneg h1)
  refine le_min (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (sub_nonpos.2 hK)))
    (Real.exp_le_exp.2 ?_)
  rcases le_total τ 1 with h1 | h1
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d)
      (sub_nonpos.2 hK)).trans (sub_nonneg.2 h1)
  have hdu : (1 : ℝ) ≤ d * u := one_le_mul_of_one_le_of_one_le hd1 hu1
  have h2 : (d : ℝ) * (kernelK k₀ u z 0 - u * τ) ≤ d * (u - u * τ) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hdu (sub_nonneg.2 h1)]

private theorem tendsto_critWeight (h : SatisfiesK2 k₀ 1 φ) (hd : 1 ≤ d)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) {τ : ℝ} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) :
    Tendsto (fun u : ℝ≥0 => critWeight k₀ u θ τ) atTop
      (𝓝 ((Ioo (0 : ℝ) 1).indicator (fun _ => Real.exp (-(d * noiseH k₀ θ))) τ)) := by
  have hu : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases hτ0.lt_or_gt with hneg | hpos
  · rw [indicator_of_notMem fun hm => hneg.not_gt hm.1]
    simp only [critWeight_eq_zero h _ hθ hneg.le]
    exact tendsto_const_nhds
  have hut := hu.atTop_mul_const hpos
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hut.const_mul_atTop hd0)
  rcases hτ1.lt_or_gt with h1 | h1
  · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) 1 from ⟨hpos, h1⟩)]
    have hlim := (((tendsto_integral_noiseH h θ).comp hut).const_mul (d : ℝ)).neg.rexp.sub hexp
    rw [sub_zero] at hlim
    refine hlim.congr fun u => ?_
    set a : ℝ≥0 := u * ⟨τ, hpos.le⟩ with ha
    have haτ : (a : ℝ) = u * τ := rfl
    have hau : a ≤ u := mul_le_of_le_one_right' (by exact_mod_cast h1.le)
    simp only [Function.comp_apply, critWeight_eq, ← haτ, kernelK_crit h hau hθ]
    ring_nf
  · rw [indicator_of_notMem fun hm => h1.not_gt hm.2]
    have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((hu.atTop_mul_const (sub_pos.2 h1)).const_mul_atTop hd0)
    refine squeeze_zero (g := fun u : ℝ≥0 => Real.exp (-(d * (u * (τ - 1)))))
      (fun u => critWeight_nonneg h u θ τ) (fun u => ?_) hlim
    rw [critWeight_eq]
    refine (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.2 ?_)
    rw [← mul_neg (d : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hd0.le
    linarith [(Separable.kernelK_mem_Icc_of_satisfiesK2 h u (Real.exp (-(u * τ)) • θ) 0).2]

private theorem integral_mul_noiseDensity_crit (h : SatisfiesK2 k₀ 1 φ) (hd : 1 ≤ d)
    {u : ℝ≥0} (hu : 1 ≤ u) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    ∫ z, g z * noiseDensity k₀ d u z
      = ∫ θ, (∫ τ, g (Real.exp (-(u * τ)) • θ.1) * critWeight k₀ u θ.1 τ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hu0 : (0 : ℝ) < u := zero_lt_one.trans_le (by exact_mod_cast hu)
  rw [integral_eq_integral_toSphere (integrable_mul_noiseDensity h d u hg)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  dsimp only
  rw [integral_Ioi_eq_integral_exp hu0, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  have hρ : (noiseRho d d u)⁻¹ ^ 2 = (u : ℝ)⁻¹ := by
    rw [noiseRho, ite_eq_left rfl, inv_pow, Real.sq_sqrt u.coe_nonneg]
  have hpow : ∀ r : ℝ, r * r ^ (d - 1) = r ^ d := fun r => mul_pow_sub_one (by omega) r
  simp only [noiseDensity, critWeight, hρ, ← hpow]
  field_simp

private theorem norm_inner_crit_le (h : SatisfiesK2 k₀ 1 φ) (hd : 1 ≤ d) {u : ℝ≥0} (hu : 1 ≤ u)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) (τ : ℝ) :
    ‖g (Real.exp (-(u * τ)) • θ) * critWeight k₀ u θ τ‖ ≤ M * critBound τ := by
  rw [norm_mul]
  exact mul_le_mul (hM _) (norm_critWeight_le h hd hu hθ τ) (norm_nonneg _)
    ((abs_nonneg _).trans (hM 0))

private theorem tendsto_crit (h : SatisfiesK2 k₀ 1 φ) (hd : 1 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Tendsto (fun u : ℝ≥0 => ∫ z, g z * noiseDensity k₀ d u z) atTop
      (𝓝 ((∫ θ, Real.exp (-(d * noiseH k₀ (θ : EuclideanSpace ℝ (Fin d))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) * g 0)) := by
  have hθ : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖θ.1‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.1 θ.2
  have hmeas : ∀ u : ℝ≥0, Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ =>
      g (Real.exp (-(u * p.2)) • p.1.1) * critWeight k₀ u p.1.1 p.2 := fun u =>
    (hg.comp (by fun_prop)).mul (continuous_critWeight h u)
  have hinner : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Tendsto (fun u : ℝ≥0 => ∫ τ, g (Real.exp (-(u * τ)) • θ.1) * critWeight k₀ u θ.1 τ) atTop
        (𝓝 (Real.exp (-(d * noiseH k₀ θ.1)) * g 0)) := by
    intro θ
    have hlim : ∫ τ, (Ioo (0 : ℝ) 1).indicator (fun _ => Real.exp (-(d * noiseH k₀ θ.1))) τ * g 0
        = Real.exp (-(d * noiseH k₀ θ.1)) * g 0 := by
      rw [integral_mul_const, integral_indicator_const _ measurableSet_Ioo]
      simp
    rw [← hlim]
    refine tendsto_integral_filter_of_dominated_convergence (fun τ => M * critBound τ)
      (.of_forall fun u => ((hmeas u).comp (Continuous.prodMk_right θ)).aestronglyMeasurable)
      ?_ (integrable_critBound.const_mul M) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with u hu
      exact .of_forall fun τ => norm_inner_crit_le h hd hu hM (hθ θ) τ
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with τ hτ0 hτ1
    have hW := tendsto_critWeight h hd (hθ θ) hτ0 hτ1
    rcases hτ0.lt_or_gt with hneg | hpos
    · rw [indicator_of_notMem fun hm => hneg.not_gt hm.1, zero_mul]
      simp only [critWeight_eq_zero h _ (hθ θ) hneg.le, mul_zero]
      exact tendsto_const_nhds
    rw [mul_comm]
    refine Tendsto.mul ((hg.tendsto 0).comp ?_) hW
    have hu : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.2 tendsto_id
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hu.atTop_mul_const hpos)).smul_const θ.1
  rw [← integral_mul_const]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) (l := atTop)
    (F := fun (u : ℝ≥0) θ => ∫ τ, g (Real.exp (-(u * τ)) • θ.1) * critWeight k₀ u θ.1 τ)
    (fun _ => ∫ τ, M * critBound τ)
    (.of_forall fun u => ((hmeas u).stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with u hu
      exact .of_forall fun θ => norm_integral_le_of_norm_le (integrable_critBound.const_mul M)
        (.of_forall fun τ => norm_inner_crit_le h hd hu hM (hθ θ) τ))
    (integrable_const _) (.of_forall hinner)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with u hu
  exact (integral_mul_noiseDensity_crit h hd hu hg).symm

/-! ## The statements for `γ ≥ d` -/

/-- The masses of the measures `ν_u`, `u ≥ 1`, are bounded, uniformly in the kernel. -/
theorem exists_integral_noiseDensity_le (hd : 1 ≤ d) (hγ : (d : ℝ) ≤ γ) :
    ∃ C : ℝ, ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ → ∀ u : ℝ≥0, 1 ≤ u →
      Integrable (noiseDensity k₀ γ u) ∧ ∫ z, noiseDensity k₀ γ u z ≤ C := by
  have hint : ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ → ∀ u : ℝ≥0,
      Integrable (noiseDensity k₀ γ u) := fun k₀ φ h u => by
    simpa using integrable_mul_noiseDensity h γ u (g := fun _ => (1 : ℝ)) continuous_const
  rcases hγ.eq_or_lt with rfl | hlt
  · refine ⟨(∫ τ, 1 * critBound τ) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ,
      fun k₀ φ h u hu => ⟨hint k₀ φ h u, ?_⟩⟩
    have heq := integral_mul_noiseDensity_crit h hd hu (g := fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul] at heq ⊢
    rw [heq]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (.of_forall fun θ => ?_))
    exact norm_integral_le_of_norm_le integrable_critBound
      (.of_forall (norm_critWeight_le h hd hu (mem_sphere_zero_iff_norm.1 θ.2)))
  · exact ⟨_, fun k₀ φ h u _ => ⟨hint k₀ φ h u, integral_noiseDensity_le_of_lt h hlt u⟩⟩

/-- `∫ g dν_u → c_{γ,k₀} g(0)` as `u → ∞`, for bounded continuous `g`. -/
theorem tendsto_integral_mul_noiseDensity (hd : 1 ≤ d) (h : SatisfiesK2 k₀ 1 φ)
    (hγ : (d : ℝ) ≤ γ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hgb : ∃ M, ∀ z, |g z| ≤ M) :
    Tendsto (fun u : ℝ≥0 => ∫ z, g z * noiseDensity k₀ γ u z) atTop
      (𝓝 (noiseConst d γ k₀ * g 0)) := by
  obtain ⟨M, hM⟩ := hgb
  rcases hγ.eq_or_lt with rfl | hlt
  · rw [noiseConst, ite_eq_left rfl]
    exact tendsto_crit h hd hg hM
  · rw [noiseConst, ite_eq_right hlt.ne']
    exact tendsto_integral_mul_noiseDensity_of_lt h hlt hg hM

/-- `c_{γ,k₀} > 0` for `γ ≥ d` (the integral defining it converges). -/
theorem noiseConst_pos_of_satisfiesK2 (hd : 1 ≤ d) (h : SatisfiesK2 k₀ 1 φ) (hγ : (d : ℝ) ≤ γ) :
    0 < noiseConst d γ k₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hH := continuous_noiseH h
  rw [noiseConst]
  split_ifs with heq
  · have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := ⟨toSphere_ne_zero _⟩
    exact integral_exp_pos (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))
  · exact integral_exp_pos (integrable_exp_noiseH h (lt_of_le_of_ne hγ (Ne.symm heq)))

end MatrixChaos.Noise
