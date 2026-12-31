module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Angular
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The truncated dipole

The test functions which replace the Newtonian kernel in Step D3 of `sections/13-bshells.tex`
(lines 211–218): `x_i G(|x|²)` with a smooth profile `G`, in particular with the profile
`g(t) = t^{-d/2}` for `t ≥ 1`, `g(t) = 0` for `t ≤ 1/2`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open AnomalousScaling QuenchedIntermittency.ShellGrowth
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- The function `x_i G(|x|²)`. -/
@[expose] noncomputable def radialDipole (i : Fin d) (G : ℝ → ℝ) (x : Vec d) : ℝ :=
  x i * G (vecNormSq x)

theorem contDiff_vecNormSq : ContDiff ℝ ∞ (vecNormSq : Vec d → ℝ) := by
  unfold vecNormSq vecDot
  fun_prop

theorem contDiff_radialDipole (i : Fin d) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (radialDipole i G) :=
  (contDiff_apply ℝ ℝ i).mul (hG.comp contDiff_vecNormSq)

theorem coordDeriv_eq_of_hasFDerivAt {f : Vec d → ℝ} {f' : Vec d →L[ℝ] ℝ} {x : Vec d}
    (h : HasFDerivAt f f' x) (b : Fin d) : coordDeriv b f x = f' (Pi.single b 1) := by
  rw [coordDeriv, h.fderiv]

theorem hasFDerivAt_vecNormSq (x : Vec d) :
    HasFDerivAt (vecNormSq : Vec d → ℝ)
      (∑ k, (2 * x k) • (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) k x).mul (hasFDerivAt_apply k x)
  refine h.congr_fderiv (Finset.sum_congr rfl fun k _ ↦ ?_)
  ext v
  simp
  ring

/-- The chain rule for radial functions. -/
theorem coordDeriv_radial {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (b : Fin d) (x : Vec d) :
    coordDeriv b (fun y ↦ G (vecNormSq y)) x = 2 * x b * deriv G (vecNormSq x) := by
  have h : HasFDerivAt (fun y ↦ G (vecNormSq y)) _ x :=
    (hG.differentiable (by simp) (vecNormSq x)).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_vecNormSq x)
  rw [coordDeriv_eq_of_hasFDerivAt h]
  simp [Pi.single_apply]
  ring

theorem coordDeriv_mul {f g : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (b : Fin d)
    (x : Vec d) :
    coordDeriv b (fun y ↦ f y * g y) x = coordDeriv b f x * g x + f x * coordDeriv b g x := by
  rw [coordDeriv_eq_of_hasFDerivAt ((hf.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hg.differentiable (by simp) x).hasFDerivAt)]
  simp [coordDeriv]
  ring

theorem coordDeriv_apply (i b : Fin d) (x : Vec d) :
    coordDeriv b (fun y : Vec d ↦ y i) x = if i = b then 1 else 0 := by
  rw [coordDeriv_eq_of_hasFDerivAt (hasFDerivAt_apply i x)]
  simp [Pi.single_apply]

/-- `∂_b (x_i G(|x|²)) = δ_{ib} G + 2 x_i x_b G'`. -/
theorem coordDeriv_radialDipole (i b : Fin d) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x : Vec d) :
    coordDeriv b (radialDipole i G) x =
      (if i = b then 1 else 0) * G (vecNormSq x) + 2 * (x i * x b) * deriv G (vecNormSq x) := by
  have hq : ContDiff ℝ ∞ fun y : Vec d ↦ G (vecNormSq y) := hG.comp contDiff_vecNormSq
  unfold radialDipole
  rw [coordDeriv_mul (contDiff_apply ℝ ℝ i) hq, coordDeriv_apply, coordDeriv_radial hG]
  ring

/-- The profile `4 t G'' + (2d+4) G'` of the Laplacian of `x_i G(|x|²)`. -/
@[expose] noncomputable def laplaceProfile (d : ℕ) (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * t * deriv (deriv G) t + (2 * d + 4) * deriv G t

theorem contDiff_deriv_profile {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (deriv G) :=
  (contDiff_infty_iff_deriv.1 hG).2

/-- `Δ (x_i G(|x|²)) = x_i (4 |x|² G'' + (2d+4) G')`. -/
theorem laplacian_radialDipole (i : Fin d) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x : Vec d) :
    ∑ b, coordDeriv b (coordDeriv b (radialDipole i G)) x =
      radialDipole i (laplaceProfile d G) x := by
  have hG1 := contDiff_deriv_profile hG
  have hq (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun y : Vec d ↦ F (vecNormSq y) :=
    hF.comp contDiff_vecNormSq
  have hc (k : Fin d) : ContDiff ℝ ∞ fun y : Vec d ↦ y k := contDiff_apply ℝ ℝ k
  have h (b : Fin d) : coordDeriv b (coordDeriv b (radialDipole i G)) x =
      (if i = b then 1 else 0) * (4 * x b * deriv G (vecNormSq x)) +
        2 * x i * deriv G (vecNormSq x) + 4 * x i * deriv (deriv G) (vecNormSq x) * (x b * x b) := by
    have e : coordDeriv b (radialDipole i G) = fun y ↦ ∑ j : Fin 2,
        ![G (vecNormSq y) * (if i = b then 1 else 0),
          (y i * y b * deriv G (vecNormSq y)) * 2] j := by
      funext y
      rw [coordDeriv_radialDipole i b hG]
      simp
      ring
    rw [e]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs := coordDeriv_sum Finset.univ (f := fun (j : Fin 2) (y : Vec d) ↦
      ![G (vecNormSq y) * (if i = b then 1 else 0),
          (y i * y b * deriv G (vecNormSq y)) * 2] j) (fun j _ ↦ by
        fin_cases j
        · exact (hq G hG).mul contDiff_const
        · exact (((hc i).mul (hc b)).mul (hq _ hG1)).mul contDiff_const) b x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    rw [hs, coordDeriv_mul_const (hq G hG),
      coordDeriv_mul_const (((hc i).mul (hc b)).mul (hq _ hG1)),
      coordDeriv_mul ((hc i).mul (hc b)) (hq _ hG1), coordDeriv_mul (hc i) (hc b),
      coordDeriv_radial hG, coordDeriv_radial hG1, coordDeriv_apply, coordDeriv_apply]
    by_cases hib : i = b
    · subst hib
      simp only [ite_true]
      ring
    · simp only [hib, ite_false, ite_true]
      ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ b, x b * x b = vecNormSq x from rfl, radialDipole, laplaceProfile]
  ring

/-! ### The truncated power -/

/-- The profile `g(t) = t^{-d/2}` for `t ≥ 1`, `g(t) = 0` for `t ≤ 1/2`. -/
@[expose] noncomputable def dipoleProfile (d : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1) * t ^ (-((d : ℝ) / 2))

theorem dipoleProfile_of_le {t : ℝ} (ht : t ≤ 1 / 2) : dipoleProfile d t = 0 := by
  rw [dipoleProfile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem dipoleProfile_of_ge {t : ℝ} (ht : 1 ≤ t) :
    dipoleProfile d t = t ^ (-((d : ℝ) / 2)) := by
  rw [dipoleProfile, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem contDiff_dipoleProfile (d : ℕ) : ContDiff ℝ ∞ (dipoleProfile d) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  rcases lt_or_ge t (1 / 2) with ht | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with s hs
    exact dipoleProfile_of_le hs.le
  · refine ContDiffAt.mul ?_ (Real.contDiffAt_rpow_const_of_ne (by linarith))
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt

theorem deriv_dipoleProfile_of_gt {t : ℝ} (ht : 1 < t) :
    deriv (dipoleProfile d) t = -((d : ℝ) / 2) * t ^ (-((d : ℝ) / 2) - 1) := by
  have h : dipoleProfile d =ᶠ[𝓝 t] fun s ↦ s ^ (-((d : ℝ) / 2)) :=
    (eventually_gt_nhds ht).mono fun s hs ↦ dipoleProfile_of_ge hs.le
  rw [h.deriv_eq]
  exact (Real.hasDerivAt_rpow_const (.inl (by linarith))).deriv

theorem laplaceProfile_dipoleProfile_of_gt {t : ℝ} (ht : 1 < t) :
    laplaceProfile d (dipoleProfile d) t = 0 := by
  have h : deriv (dipoleProfile d) =ᶠ[𝓝 t] fun s ↦ -((d : ℝ) / 2) * s ^ (-((d : ℝ) / 2) - 1) :=
    (eventually_gt_nhds ht).mono fun s hs ↦ deriv_dipoleProfile_of_gt hs
  have h0 : (0 : ℝ) < t := by linarith
  rw [laplaceProfile, h.deriv_eq, deriv_dipoleProfile_of_gt ht,
    ((Real.hasDerivAt_rpow_const (.inl h0.ne')).const_mul _).deriv,
    Real.rpow_sub_one h0.ne' (-((d : ℝ) / 2) - 1)]
  field_simp
  ring

theorem deriv_dipoleProfile_of_lt {t : ℝ} (ht : t < 1 / 2) : deriv (dipoleProfile d) t = 0 := by
  have h : dipoleProfile d =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (eventually_lt_nhds ht).mono fun s hs ↦ dipoleProfile_of_le hs.le
  rw [h.deriv_eq, deriv_const]

/-! ### The kernel -/

/-- The kernel `∂_b (w_i/|w|^d) = (δ_{ib} - d ŵ_i ŵ_b)/|w|^d`. -/
@[expose] noncomputable def dipoleKernel (i b : Fin d) (w : Vec d) : ℝ :=
  dipoleAngle i b ((vecNorm w)⁻¹ • w) * (vecNorm w ^ d)⁻¹

/-- The kernel of the truncated dipole. -/
@[expose] noncomputable def smoothKernel (i b : Fin d) : Vec d → ℝ :=
  coordDeriv b (radialDipole i (dipoleProfile d))

theorem contDiff_smoothKernel (i b : Fin d) : ContDiff ℝ ∞ (smoothKernel i b) :=
  contDiff_coordDeriv (contDiff_radialDipole i (contDiff_dipoleProfile d)) b

theorem rpow_neg_half_vecNormSq (x : Vec d) :
    vecNormSq x ^ (-((d : ℝ) / 2)) = (vecNorm x ^ d)⁻¹ := by
  rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg x),
    show ((2 : ℕ) : ℝ) * -((d : ℝ) / 2) = -d by push_cast; ring, Real.rpow_neg (vecNorm_nonneg x),
    Real.rpow_natCast]

/-- Off the unit ball the truncated kernel is the kernel. -/
theorem smoothKernel_of_gt (i b : Fin d) {x : Vec d} (hx : 1 < vecNorm x) :
    smoothKernel i b x = dipoleKernel i b x := by
  have hq : 1 < vecNormSq x := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact one_lt_pow₀ hx two_ne_zero
  have h0 : vecNormSq x ≠ 0 := by linarith
  rw [smoothKernel, coordDeriv_radialDipole i b (contDiff_dipoleProfile d),
    dipoleProfile_of_ge hq.le, deriv_dipoleProfile_of_gt hq, Real.rpow_sub_one h0,
    rpow_neg_half_vecNormSq, dipoleKernel, dipoleAngle, ← vecNorm_sq_eq_vecNormSq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end QuenchedIntermittency.ShellQuadrupole
