module

public import IntermittentField.Inviscid.Sobolev.Energy.Approx
import IntermittentField.Inviscid.Sobolev.Energy.Eval
public import IntermittentField.Inviscid.Balance.Flux.Defs

/-!
# The distributional derivative against a real smooth test

`sections/07-inviscid.tex:244`. If `J^{-θ} ∂_j w = z` with `w = F` (a real function), and `φ` is real smooth
with compact support, `J^θ φ = q`, and `F = U` on `supp φ`, then `Re ⟪z, q⟫ = -∫ U ∂_jφ` (`ivsob_deriv_eval`):
the pairing of `∂_j w ∈ H^{-θ}` with `φ ∈ H^θ`.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology Homogenization LineDeriv
open scoped SchwartzMap ComplexInnerProductSpace

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (Eucl d))

/-- The directional derivative of `g ∘ ofLp` along `e_i` is the `i`-th partial derivative of `g`. -/
theorem ivsob_fderiv_ofLp {g : Vec d → ℝ} (hg : Differentiable ℝ g) (x : Eucl d) (i : Fin d) :
    fderiv ℝ (fun y : Eucl d ↦ g (WithLp.ofLp y)) x (EuclideanSpace.single (𝕜 := ℝ) i 1) =
      fderiv ℝ g (WithLp.ofLp x) (basisVec i) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have h1 : HasFDerivAt (fun y : Eucl d ↦ g (WithLp.ofLp y))
      ((fderiv ℝ g (WithLp.ofLp x)).comp (L : (Eucl d) →L[ℝ] Vec d)) x :=
    ((hg _).hasFDerivAt).comp x L.hasFDerivAt
  rw [h1.fderiv]
  simp [L, basisVec]
  congr 1

/-- **`Re ⟪J^{-θ} ∂_j w, J^θ φ⟫ = -∫ U ∂_jφ`** (07:244). -/
theorem ivsob_deriv_eval {θ : ℝ} {w z : L2 d} {j : Fin d}
    (hz : besselPotential (Eucl d) ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1)
      (Lp.toTemperedDistribution w)) = Lp.toTemperedDistribution z)
    {F U φ : Vec d → ℝ} (hw : (w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (F (WithLp.ofLp x)))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hFU : ∀ x ∈ tsupport φ, F x = U x)
    {S q : L2 d} (hS : (S : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (φ (WithLp.ofLp x)))
    (hq : besselPotential (Eucl d) ℂ θ (Lp.toTemperedDistribution S) = Lp.toTemperedDistribution q) :
    (⟪z, q⟫ : ℂ).re = -∫ x, U x * fderiv ℝ φ x (basisVec j) := by
  let e : (Eucl d) ≃ₜ Vec d := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hφE : ContDiff ℝ (⊤ : ℕ∞) (fun x : Eucl d ↦ φ (WithLp.ofLp x)) :=
    hφ.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff
  have hcE : HasCompactSupport (fun x : Eucl d ↦ φ (WithLp.ofLp x)) := hc.comp_homeomorph e
  obtain ⟨-, h2⟩ := ivsob_dist_re_eval (J := lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1)
    (Lp.toTemperedDistribution w)) hz hφE hcE hS hq
  rw [← h2, lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply]
  set φC := (hcE.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφE) with hφC
  have hder (x : Eucl d) : (∂_{EuclideanSpace.single (𝕜 := ℝ) j 1} φC) x =
      Complex.ofReal (fderiv ℝ φ (WithLp.ofLp x) (basisVec j)) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hφE.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
    rw [show (φC : (Eucl d) → ℂ) = Complex.ofRealCLM ∘ (fun y : Eucl d ↦ φ (WithLp.ofLp y)) from rfl,
      h3.fderiv]
    simp [ivsob_fderiv_ofLp (hφ.differentiable (by simp)) x j]
  have hae : (fun x : Eucl d ↦ (-∂_{EuclideanSpace.single (𝕜 := ℝ) j 1} φC) x • (w : (Eucl d) → ℂ) x) =ᵐ[volume]
      fun x ↦ Complex.ofReal (-(fderiv ℝ φ (WithLp.ofLp x) (basisVec j) * F (WithLp.ofLp x))) := by
    filter_upwards [hw] with x hx
    simp only [neg_apply, hder, hx, smul_eq_mul]
    push_cast
    ring
  have hint (G : Vec d → ℝ) : ∫ x : Eucl d, G (WithLp.ofLp x) = ∫ y, G y :=
    (PiLp.volume_preserving_ofLp (Fin d)).integral_comp e.measurableEmbedding G
  rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re,
    hint (fun y : Vec d ↦ -(fderiv ℝ φ y (basisVec j) * F y)), integral_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases h0 : fderiv ℝ φ y (basisVec j) = 0
  · simp [h0]
  · show fderiv ℝ φ y (basisVec j) * F y = U y * fderiv ℝ φ y (basisVec j)
    rw [hFU y (support_fderiv_subset ℝ (fun h ↦ h0 (by simp [h])))]
    ring
end IntermittentField
