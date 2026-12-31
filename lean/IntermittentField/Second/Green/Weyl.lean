module

public import SpontaneousStochasticity.Radial.HarmonicMean

/-! # Weyl's lemma for a locally integrable distributional solution

`sections/10-second.tex:69` ("the mean value property"). AZ/Superdiffusion prove the representative half of
Weyl's lemma for weakly harmonic `H¹` functions (`exists_harmonicRepresentative`). Here the same mollification
argument is run for a function `u` which is only locally integrable and satisfies `∫_U u Δψ = 0` for
`ψ ∈ C^∞_c(U)`: the components of the field `∇ũ + F` of Lemma 13.2(i) are of this kind. Only the `H¹` specific
steps change (local integrability, smoothness of the mollification, vanishing of its Laplacian); the radial
reproducing identity and the commutation of the two mollifications are the public lemmas of the Weyl chain.
-/

public section

open MeasureTheory Metric Homogenization Algsuperdiff.Section4.Provider.ExcessDecay.Schauder Topology
open scoped Convolution

namespace IntermittentField

variable {d : ℕ}

/-- The mollification of the zero extension of a distributional solution has vanishing Laplacian
at every `A` whose reflected kernel is supported in `U`. -/
private theorem sgweyl_laplacian_zero {U : Set (Vec d)} (hU : IsOpen U) {u : Vec d → ℝ}
    (hu : LocallyIntegrable (U.indicator u) volume)
    (hweak : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, u x * euclideanCoordLaplacian ψ x = 0)
    {K : Vec d → ℝ} (hK_supp : HasCompactSupport K) (hK : ContDiff ℝ (⊤ : ℕ∞) K) (A : Vec d)
    (hsub : tsupport (fun y : Vec d => K (A - y)) ⊆ U) :
    euclideanCoordLaplacian (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator u) A = 0 := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => K (A - y)) := hK.comp (contDiff_const.sub contDiff_id)
  have hψ_supp : HasCompactSupport (fun y : Vec d => K (A - y)) := by
    show HasCompactSupport (K ∘ Homeomorph.subLeft A)
    simpa [Function.comp_def] using hK_supp.comp_homeomorph (Homeomorph.subLeft A)
  have h0 := hweak _ hψ hψ_supp hsub
  have h1 : ∫ y in U, u y * euclideanCoordLaplacian K (A - y) ∂volume = 0 := by
    refine Eq.trans ?_ h0
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    congr 1
    exact (euclideanCoordLaplacian_comp_const_sub hK A y).symm
  rw [euclideanCoordLaplacian_convolution_left hK_supp hK hu, convolution_def]
  simpa using (integral_mul_indicator_const_sub_eq_setIntegral hU.measurableSet A
    (euclideanCoordLaplacian K) u).trans h1

/-- A distributional solution is a.e. its mollification by the radial kernel, on the inner region. -/
private theorem sgweyl_conv [NeZero d] {U : Set (Vec d)} (hU : IsOpen U) {u : Vec d → ℝ}
    (hu : LocallyIntegrable (U.indicator u) volume)
    (hweak : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, u x * euclideanCoordLaplacian ψ x = 0)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᵐ p ∂(volume : Measure (Vec d)), p ∈ innerRegion U eps →
      (weylKernel d (eps / 2) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator u) p = u p := by
  classical
  set rho : ℝ := eps / 2 with hrhodef
  have hrho : 0 < rho := by rw [hrhodef]; linarith only [heps]
  set g : Vec d → ℝ := U.indicator u with hgdef
  set K : Vec d → ℝ := weylKernel d rho with hKdef
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := weylKernel_contDiff
  have hKc : Continuous K := weylKernel_continuous
  have hK_supp : HasCompactSupport K := weylKernel_hasCompactSupport hrho
  have hKsub : tsupport K ⊆ closedBall (0 : Vec d) rho := tsupport_weylKernel_subset hrho
  set v : Vec d → ℝ := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hvdef
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) hK_supp hK hu
  change ∀ᵐ p ∂(volume : Measure (Vec d)), p ∈ innerRegion U eps → v p = u p
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_cast)
  have hball : ∀ p ∈ innerRegion U eps, ∀ y ∈ ball p rho, ∀ r : ℝ, r ≤ rho → closedBall y r ⊆ U := by
    intro p hp y hy r hr
    refine subset_trans (closedBall_subset_closedBall' ?_) hp
    have hyp : dist y p < rho := mem_ball.1 hy
    rw [hrhodef] at hr hyp
    linarith only [hr, hyp]
  have hae : ∀ᵐ x₀ ∂(volume : Measure (Vec d)),
      Filter.Tendsto (fun n : ℕ =>
        (((weylBump (d := d) hrho n).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀) Filter.atTop (𝓝 (g x₀)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      (tendsto_weylBump_rOut hrho)
      (Filter.Eventually.of_forall (weylBump_rOut_le_two_mul_rIn hrho)) hu
  filter_upwards [hae] with x₀ hx₀ hmem
  have hstep : ∀ n : ℕ,
      (((weylBump (d := d) hrho n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀
        = (((weylBump (d := d) hrho n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x₀ := by
    intro n
    set b : Vec d → ℝ := (weylBump (d := d) hrho n).normed volume with hbdef
    have hbC : ContDiff ℝ (⊤ : ℕ∞) b := (weylBump (d := d) hrho n).contDiff_normed (n := (⊤ : ℕ∞))
    have hbc : Continuous b := hbC.continuous
    have hb_supp : HasCompactSupport b := (weylBump (d := d) hrho n).hasCompactSupport_normed
    set w : Vec d → ℝ := b ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hwdef
    have hw : ContDiff ℝ 2 w :=
      (HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := volume) hb_supp hbC hu).of_le (by norm_cast)
    have hwzero : ∀ y ∈ ball x₀ rho, euclideanCoordLaplacian w y = 0 := by
      intro y hy
      exact sgweyl_laplacian_zero hU hu hweak hb_supp hbC y
        ((tsupport_comp_const_sub_subset_closedBall (tsupport_weylBump_normed_subset hrho n) y).trans
          (hball x₀ hmem y hy _ (weylBump_rOut_le hrho n)))
    have hrepr : (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x₀ = w x₀ :=
      convolution_weylKernel_eq_self hw hrho hwzero
    rw [← hrepr, hwdef, convolution_mollify_comm hK_supp hKc hb_supp hbc hu x₀]
  have hlimv : Filter.Tendsto (fun n : ℕ =>
      (((weylBump (d := d) hrho n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x₀)
      Filter.atTop (𝓝 (v x₀)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (tendsto_weylBump_rOut hrho) hv.continuous x₀
  have hgv : g x₀ = v x₀ := tendsto_nhds_unique (hx₀.congr fun n => hstep n) hlimv
  rw [← hgv, hgdef, Set.indicator_of_mem (self_mem_of_mem_innerRegion heps.le hmem)]

/-- **Weyl's lemma (representative half) for a locally integrable distributional solution**: for `ε > 0`
there is a `C^∞` function equal to `u` a.e. on the inner region `{p | closedBall p ε ⊆ U}`. -/
theorem sgweyl [NeZero d] {U : Set (Vec d)} (hU : IsOpen U) {u : Vec d → ℝ}
    (hu : LocallyIntegrable (U.indicator u) volume)
    (hweak : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, u x * euclideanCoordLaplacian ψ x = 0)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      ∀ᵐ p ∂(volume : Measure (Vec d)), p ∈ innerRegion U eps → v p = u p :=
  ⟨_, HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (weylKernel_hasCompactSupport (half_pos heps)) weylKernel_contDiff hu,
    sgweyl_conv hU hu hweak heps⟩

/-- The interior `L^∞` bound by the `L¹` norm for a distributional solution, with a constant depending
only on `d` and the distance `ε` to the boundary. -/
theorem sgweyl_bound (d : ℕ) [NeZero d] {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set (Vec d)}, IsOpen U → ∀ {u : Vec d → ℝ}, IntegrableOn u U →
      (∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ x in U, u x * euclideanCoordLaplacian ψ x = 0) →
      ∀ᵐ p ∂(volume : Measure (Vec d)), p ∈ innerRegion U eps → |u p| ≤ C * ∫ x in U, |u x| := by
  obtain ⟨C, hC⟩ := (weylKernel_continuous (d := d) (eps := eps / 2)).bounded_above_of_compact_support
    (weylKernel_hasCompactSupport (half_pos heps))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun {U} hU {u} hu hweak => ?_⟩
  have hg : Integrable (U.indicator u) volume := (integrable_indicator_iff hU.measurableSet).2 hu
  filter_upwards [sgweyl_conv hU hg.locallyIntegrable hweak heps] with p hp hmem
  have e : ∫ t, |U.indicator u (p - t)| = ∫ x in U, |u x| := by
    rw [integral_sub_left_eq_self (fun t => |U.indicator u t|) volume p,
      ← integral_indicator hU.measurableSet]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ U <;> simp [hx])
  rw [← hp hmem, convolution_def, ← Real.norm_eq_abs, ← e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.comp_sub_left p).abs.const_mul C)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [ContinuousLinearMap.lsmul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)

end IntermittentField
