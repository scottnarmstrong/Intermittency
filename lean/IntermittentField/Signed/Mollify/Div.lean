module

public import IntermittentField.Signed.Mollify.Apply
import IntermittentField.Signed.Mollify.Conv
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral

/-!
# Mollification commutes with divergence and gradient

`sections/07-inviscid.tex:219-225`: if `∇ · j = 0` in `D` (as functionals `T l`, `j = (T l)_l`), then the
mollification `S_ε j` is divergence free where `B(x, ε) ⊆ D` (`sgmol_div_free`); and `S_ε ∇u = ∇ S_ε u`
(`sgmol_grad_comm`), where `∇u` is the distributional gradient, evaluated against `ρ_ε(x - ·)`.
-/

public section

namespace IntermittentField

open MeasureTheory Metric
open scoped Convolution

variable {d : ℕ}

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`S_ε j` is divergence free** (07:219-225): if `∑ l, T l (∂_l f) = 0` for every test function `f`
supported in `O`, then `∑ l, ∂_l (x ↦ T l (ρ_ε(x - ·))) = 0` at every `x` of an open `W` with `B(x, ε) ⊆ O`. -/
theorem sgmol_div_free {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (heven : ∀ x, ρ (-x) = ρ x)
    (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} {T : Fin d → (E → ℝ) → ℝ}
    (hT : ∀ l, SgmolBounded s O (T l))
    (hdiv : ∀ f ∈ SgmolTest O, ∑ l, T l (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) = 0)
    {ε : ℝ} (hε : 0 < ε) {W : Set E} (hW : IsOpen W) (hWO : ∀ x ∈ W, ball x ε ⊆ O) {x : E} (hx : x ∈ W) :
    ∑ l, fderiv ℝ (fun x ↦ T l (fun y ↦ sgmolRho ρ ε (x - y))) x (EuclideanSpace.single l 1) = 0 := by
  have hmem := sgmolRho_shift_mem hρ hsupp hε (hWO x hx)
  have h1 : ∀ l, fderiv ℝ (fun x ↦ T l (fun y ↦ sgmolRho ρ ε (x - y))) x (EuclideanSpace.single l 1) =
      -T l (fun y ↦ fderiv ℝ (fun y : E ↦ sgmolRho ρ ε (x - y)) y (EuclideanSpace.single l 1)) := by
    intro l
    rw [(sgmol_contDiff_apply hρ heven hsupp (hT l) hε hW hWO).2 x hx]
    have hneg : (fun y ↦ fderiv ℝ (sgmolRho ρ ε) (x - y) (EuclideanSpace.single l 1)) =
        (-1 : ℝ) • (fun y ↦ fderiv ℝ (fun y : E ↦ sgmolRho ρ ε (x - y)) y (EuclideanSpace.single l 1))
          + (0 : ℝ) • (fun y ↦ fderiv ℝ (fun y : E ↦ sgmolRho ρ ε (x - y)) y (EuclideanSpace.single l 1)) := by
      funext y
      simp [sgmol_fderiv_shift (sgmolRho_contDiff hρ ε)]
    have hd := sgmol_deriv_mem (sgmolRho_contDiff hρ ε) hmem (EuclideanSpace.single l 1)
    have hd' : (fun y ↦ fderiv ℝ (fun y : E ↦ sgmolRho ρ ε (x - y)) y (EuclideanSpace.single l 1)) ∈
        SgmolTest O := by
      have := (SgmolTest.comb hd hd (-1) 0)
      convert this using 1
      funext y
      simp [sgmol_fderiv_shift (sgmolRho_contDiff hρ ε)]
    rw [hneg, (hT l).1 _ hd' _ hd' (-1) 0]
    ring
  simp only [h1, Finset.sum_neg_distrib]
  rw [hdiv _ hmem, neg_zero]

/-- The gradient commutes with mollification of a locally integrable function: `S_ε u` is smooth, and
`∂_w S_ε u (x) = ∫ (∂_w ρ_ε)(x - y) u(y) dy`. -/
theorem sgmol_fderiv_sgmolS {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1)
    {ε : ℝ} (hε : 0 < ε) {u : E → ℝ} (hu : LocallyIntegrable u volume) (x w : E) :
    fderiv ℝ (sgmolS ρ ε u) x w = ∫ y, fderiv ℝ (sgmolRho ρ ε) (x - y) w * u y := by
  have hκ := sgmolRho_contDiff hρ ε
  have hc := sgmolRho_hasCompactSupport hsupp hε
  have hfun : sgmolS ρ ε u = sgmolRho ρ ε ⋆[mulℝ] u :=
    funext (sgmolS_apply_eq_convolution ρ ε u)
  rw [hfun, (hc.hasFDerivAt_convolution_left mulℝ (hκ.of_le (by simp))
    hu x).fderiv, convolution_def]
  have hex : Integrable (fun t ↦ ContinuousLinearMap.precompL E mulℝ (fderiv ℝ (sgmolRho ρ ε) t) (u (x - t)))
      volume := by
    exact ((hc.fderiv ℝ).convolutionExists_left (ContinuousLinearMap.precompL E mulℝ)
      (hκ.continuous_fderiv (by simp)) hu) x
  rw [ContinuousLinearMap.integral_apply hex]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have := integral_sub_left_eq_self (μ := (volume : Measure E))
    (fun y ↦ fderiv ℝ (sgmolRho ρ ε) (x - y) w * u y) x
  rw [← this]
  simp [mul_comm]

/-- `S_ε u` is smooth for locally integrable `u`. -/
theorem sgmol_contDiff_sgmolS {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1)
    {ε : ℝ} (hε : 0 < ε) {u : E → ℝ} (hu : LocallyIntegrable u volume) :
    ContDiff ℝ (⊤ : ℕ∞) (sgmolS ρ ε u) := by
  have hfun : sgmolS ρ ε u = sgmolRho ρ ε ⋆[mulℝ] u := funext (sgmolS_apply_eq_convolution ρ ε u)
  rw [hfun]
  exact (sgmolRho_hasCompactSupport hsupp hε).contDiff_convolution_left mulℝ (sgmolRho_contDiff hρ ε) hu

/-- **`S_ε ∇u = ∇ S_ε u`** (07:219-225): if `g` is the weak `w`-derivative of `u` in `O` (both locally
integrable), then `S_ε u` is smooth and `∂_w S_ε u (x) = S_ε g (x)` whenever `B(x, ε) ⊆ O`. -/
theorem sgmol_grad_comm {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1)
    {ε : ℝ} (hε : 0 < ε) {O : Set E} {u g : E → ℝ} (hu : LocallyIntegrable u volume) (w : E)
    (hweak : ∀ φ ∈ SgmolTest O, ∫ y, g y * φ y = -∫ y, u y * fderiv ℝ φ y w) {x : E}
    (hx : ball x ε ⊆ O) :
    ContDiff ℝ (⊤ : ℕ∞) (sgmolS ρ ε u) ∧ fderiv ℝ (sgmolS ρ ε u) x w = sgmolS ρ ε g x := by
  refine ⟨sgmol_contDiff_sgmolS hρ hsupp hε hu, ?_⟩
  have h := hweak _ (sgmolRho_shift_mem hρ hsupp hε hx)
  simp only [sgmol_fderiv_shift (sgmolRho_contDiff hρ ε), mul_neg, integral_neg, neg_neg] at h
  rw [sgmol_fderiv_sgmolS hρ hsupp hε hu, sgmolS]
  simp only [mul_comm (fderiv ℝ (sgmolRho ρ ε) _ w), mul_comm (sgmolRho ρ ε _), h]



end IntermittentField
