module

public import IntermittentField.Inviscid.Balance.Lp.Div
import IntermittentField.Inviscid.Balance.Flux.Conv
import IntermittentField.Inviscid.Negative.Path.Solution

/-!
# The flux against a smooth test function (Lemma 7.3 / 07:244)

`sections/07-inviscid.tex:244`. For `φ ∈ C_c^∞(D)`, `∫ 𝟙_D ∂_j u^{ν_n}_0[ξ] φ = -∫_D u^{ν_n} ∂_jφ` (weak
gradient) tends to `-∫ u_ξ ∂_jφ` since `𝟙_D (u^{ν_n} - u_ξ) → 0` in `H^{1-s₀} ⊆ L²` (`ivbal_conv`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- **`∂_j(χ'u)` against a smooth test function** (07:244): `∫ 𝟙_D ∂_j u^{ν_n} φ → -∫ u_ξ ∂_jφ`. -/
theorem ivsob_G_smooth (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) (j : Fin d) :
    Tendsto (fun n ↦ ∫ x, ivbalG σ₀ ω ξ n j x * φ x) atTop
      (𝓝 (-∫ x, inviscidSolution 0 ξ ω x * fderiv ℝ φ x (basisVec j))) := by
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  set u := inviscidSolution 0 ξ ω with hudef
  have huc : Continuous u := (ivbal_inviscidSolution_spec hu).1
  obtain ⟨ε, hε, hεb⟩ := ivbal_conv M hγ σ₀ hω ξ (ivbal_inviscidSolution_spec hu)
  have hψc : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ fderiv ℝ φ x (basisVec j) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψs : HasCompactSupport fun x ↦ fderiv ℝ φ x (basisVec j) := hc.fderiv_apply ℝ _
  have hψD : ∀ x ∉ D, fderiv ℝ φ x (basisVec j) = 0 := fun x hx ↦ by
    have : fderiv ℝ φ x = 0 := Function.notMem_support.1 fun h ↦ hx (hs (support_fderiv_subset ℝ h))
    simp [this]
  obtain ⟨C, hC⟩ := ivbal_smooth_hasSobolevNormLE hψc hψs 0
  have hint : Integrable (fun x ↦ u x * fderiv ℝ φ x (basisVec j)) volume :=
    (huc.mul hψc.continuous).integrable_of_hasCompactSupport hψs.mul_left
  have key n : ∫ x, ivbalG σ₀ ω ξ n j x * φ x = -(∫ x, fderiv ℝ φ x (basisVec j) *
      Set.indicator D (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) x) -
      ∫ x, u x * fderiv ℝ φ x (basisVec j) := by
    obtain ⟨U, W, hsol, hfn, hgrad, hfU, hgae⟩ := ivneg_affine_solution (ivbalNu σ₀ n) ω ξ
    have hw := U.hasWeakGradient j φ hφ hc hs
    set a := fun x ↦ fderiv ℝ φ x (basisVec j) with ha
    have h1 : ∫ x, ivbalG σ₀ ω ξ n j x * φ x = ∫ x in D, U.grad x j * φ x := by
      have : (fun x ↦ ivbalG σ₀ ω ξ n j x * φ x) =
          Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω ξ x j * φ x := by
        funext x
        by_cases hx : x ∈ D <;> simp [ivbalG, Set.indicator_of_mem, hx]
      rw [this, integral_indicator hDm]
      refine setIntegral_congr_ae hDm ?_
      filter_upwards [(ae_restrict_iff' hDm).1 hgae] with x hx hxD
      rw [hx hxD]
      rfl
    have hw' : ∫ x in D, U.grad x j * φ x = -∫ x in D, U.toFun x * a x := by linarith only [hw]
    have h2 : ∫ x in D, U.toFun x * a x = (∫ x, a x * Set.indicator D
        (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) x) + ∫ x, u x * a x := by
      have hia : Integrable (fun x ↦ a x * Set.indicator D
          (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) x) volume :=
        (ivflux_memLp hC).integrable_mul (ivflux_memLp (hεb n))
      have h3 : ∫ x in D, U.toFun x * a x = ∫ x, Set.indicator D
          (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * a x) x := by
        rw [integral_indicator hDm]
        refine setIntegral_congr_ae hDm ?_
        filter_upwards [(ae_restrict_iff' hDm).1 hfU] with x hx hxD
        rw [hx hxD]
        rfl
      have hint' : Integrable (fun x ↦ u x * a x) volume := hint
      rw [h3, ← integral_add hia hint']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx]
        ring
      · simp [Set.indicator_of_notMem hx, hψD x hx, ha]
    rw [h1, hw', h2]
    simp only [ha]
    ring
  have hlim : Tendsto (fun n ↦ ∫ x, fderiv ℝ φ x (basisVec j) *
      Set.indicator D (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hε.const_mul C)
    have h0 : HasSobolevNormLE (-0) (fun x ↦ fderiv ℝ φ x (basisVec j)) C := by simpa using hC
    have := ivbal_dual_le h0 (ivflux_hasSobolevNormLE_mono (s := 0) (by linarith [hγ.2]) (hεb n))
    simpa using this
  simpa [key] using (hlim.neg.sub_const _)
end IntermittentField
