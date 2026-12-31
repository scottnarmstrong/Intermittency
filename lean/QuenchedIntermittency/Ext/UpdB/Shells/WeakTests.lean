module

public import AnomalousScaling.Ext.Readout.Homogenization
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.HomogenizationP3

/-! # Localized tests for a gradient

The integrations by parts of Step A4.3 of `sections/13-bshells.tex` (lines 66–72): a cutoff times a
differentiable function is a test function with zero trace, and the divergence of a compactly
supported antisymmetric matrix field is orthogonal to every gradient.
-/

public section

open MeasureTheory Homogenization Filter
open scoped Topology

namespace QuenchedIntermittency

variable {d : ℕ} {U : Set (Vec d)}

/-- A cutoff times a function of class `C¹` has zero trace, with the classical gradient. -/
theorem exists_zeroTrace_cutoff_mul (hU : IsOpenBoundedConvexDomain U) {θ φ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθU : tsupport θ ⊆ U)
    (hφ : ContDiff ℝ 1 φ) :
    ∃ Ψ : H10Function U, ∀ i : Fin d, (fun x ↦ Ψ.toH1Function.grad x i) =ᵐ[volume.restrict U]
      fun x ↦ fderiv ℝ (fun y ↦ θ y * φ y) x (basisVec i) := by
  have hprod : ContDiff ℝ 1 (fun y ↦ θ y * φ y) := (hθ.of_le (by simp)).mul hφ
  let u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU hφ
  let v := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU hprod
  refine ⟨u.mulContDiffHasCompactSupportToH10 hU hθ hθc hθU, fun i ↦ ?_⟩
  exact gradCoord_ae_eq_of_toFun_eq hU.isOpen _ v (by
    rw [H1Function.mulContDiffHasCompactSupportToH10_toFun]
    rfl) i

/-- The partial derivatives of a function with zero trace and of an `H¹` function can be
exchanged in the pairing of two partial derivatives. -/
theorem integral_zeroTrace_partials_comm (f : H10Function U) (w : H1Function U) (a b : Fin d) :
    ∫ x in U, f.toH1Function.grad x a * w.grad x b =
      ∫ x in U, f.toH1Function.grad x b * w.grad x a := by
  have hD (n : ℕ) (a : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ (f.approx n) x (basisVec a)) :=
    ((f.approx_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hDc (n : ℕ) (a : Fin d) : HasCompactSupport (fun x ↦ fderiv ℝ (f.approx n) x (basisVec a)) :=
    (f.approx_hasCompactSupport n).fderiv_apply ℝ (basisVec a)
  have hDU (n : ℕ) (a : Fin d) : tsupport (fun x ↦ fderiv ℝ (f.approx n) x (basisVec a)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (basisVec a)).trans (f.approx_support_subset n)
  have hlim (a b : Fin d) : Tendsto (fun n ↦ ∫ x in U,
      fderiv ℝ (f.approx n) x (basisVec a) * w.grad x b) atTop
        (𝓝 (∫ x in U, f.toH1Function.grad x a * w.grad x b)) :=
    tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (w.gradMemL2 b)
      (fun n ↦ ((hD n a).continuous.memLp_of_hasCompactSupport (hDc n a)).restrict U)
      (f.toH1Function.gradMemL2 a) (f.tendsto_approx_grad a)
  refine tendsto_nhds_unique (hlim a b) ((hlim b a).congr fun n ↦ ?_)
  have hparts (a b : Fin d) : ∫ x in U, fderiv ℝ (f.approx n) x (basisVec a) * w.grad x b =
      -∫ x in U, w.toFun x *
        fderiv ℝ (fun y ↦ fderiv ℝ (f.approx n) y (basisVec a)) x (basisVec b) := by
    have h := w.hasWeakGradient b _ (hD n a) (hDc n a) (hDU n a)
    rw [h, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [hparts b a, hparts a b]
  congr 2
  funext x
  congr 1
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (f.approx n)) x :=
    (((f.approx_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) x
  have happ (u v : Vec d) : fderiv ℝ (fun y ↦ fderiv ℝ (f.approx n) y u) x v =
      fderiv ℝ (fderiv ℝ (f.approx n)) x v u := by
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  rw [happ, happ]
  have hs : IsSymmSndFDerivAt ℝ (f.approx n) x :=
    (f.approx_smooth n).contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs _ _

/-- The divergence of a cutoff times an antisymmetric matrix field is orthogonal to gradients. -/
theorem integral_cutoff_skew_divergence_eq_zero (hU : IsOpenBoundedConvexDomain U)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθU : tsupport θ ⊆ U) {S : Fin d → Fin d → Vec d → ℝ} (hS : ∀ a b, ContDiff ℝ 1 (S a b))
    (hskew : ∀ a b x, S a b x = -S b a x) (w : H1Function U) :
    ∑ b, ∑ a, ∫ x in U, fderiv ℝ (fun y ↦ θ y * S a b y) x (basisVec a) * w.grad x b = 0 := by
  let T (a b : Fin d) := ∫ x in U, fderiv ℝ (fun y ↦ θ y * S a b y) x (basisVec a) * w.grad x b
  have hT (a b : Fin d) : T a b = -T b a := by
    obtain ⟨Ψ, hΨ⟩ := exists_zeroTrace_cutoff_mul hU hθ hθc hθU (hS a b)
    have h := integral_zeroTrace_partials_comm Ψ w a b
    have h₁ : ∫ x in U, Ψ.toH1Function.grad x a * w.grad x b = T a b :=
      integral_congr_ae ((hΨ a).mono fun x hx ↦ congrArg (· * w.grad x b) hx)
    have h₂ : ∫ x in U, Ψ.toH1Function.grad x b * w.grad x a = -T b a := by
      rw [← integral_neg]
      refine integral_congr_ae ((hΨ b).mono fun x hx ↦ ?_)
      have he : (fun y ↦ θ y * S a b y) = fun y ↦ -(θ y * S b a y) := by
        funext y; rw [hskew a b y, mul_neg]
      have hx' : Ψ.toH1Function.grad x b = -fderiv ℝ (fun y ↦ θ y * S b a y) x (basisVec b) := by
        refine hx.trans ?_
        beta_reduce
        rw [he, fderiv_fun_neg]
        rfl
      change Ψ.toH1Function.grad x b * w.grad x a =
        -(fderiv ℝ (fun y ↦ θ y * S b a y) x (basisVec b) * w.grad x a)
      rw [hx', neg_mul]
    rw [← h₁, h, h₂]
  have hsum : ∑ b, ∑ a, T a b = -∑ b, ∑ a, T a b := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hT a b
  change ∑ b, ∑ a, T a b = 0
  linarith only [hsum]

end QuenchedIntermittency
