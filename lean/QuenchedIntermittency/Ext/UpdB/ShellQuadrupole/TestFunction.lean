module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Pairing
public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Radial
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The test function of the slope readout

Step D3 of `sections/13-bshells.tex` (lines 214–216). The dipole `x_i / |x|^d`, truncated at the
length `3^{-n}`, has gradient `scaledKernel i · n`; its Laplacian is supported in `|x| ≤ 3^{-n}` and
pairs with an affine function to `-ω` times the slope. The difference of two truncations is a test
function on the unit cube. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling QuenchedIntermittency.ShellGrowth SpontaneousStochasticity.Newton
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- The dipole truncated at the length `3^{-n}`. -/
@[expose] noncomputable def scaledDipole (i : Fin d) (n : ℤ) (x : Vec d) : ℝ :=
  ((3 : ℝ) ^ n) ^ d * ((3 : ℝ) ^ n)⁻¹ * radialDipole i (dipoleProfile d) ((3 : ℝ) ^ n • x)

/-- The Laplacian of the truncated dipole. -/
@[expose] noncomputable def scaledSource (i : Fin d) (n : ℤ) (x : Vec d) : ℝ :=
  ((3 : ℝ) ^ n) ^ d * (3 : ℝ) ^ n * dipoleSource i ((3 : ℝ) ^ n • x)

theorem coordDeriv_const_mul_comp_smul {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (c t : ℝ)
    (b : Fin d) (x : Vec d) :
    coordDeriv b (fun y ↦ c * f (t • y)) x = c * t * coordDeriv b f (t • x) := by
  have h := (((hf.differentiable (by simp) (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul t)).const_mul c)
  refine (coordDeriv_eq_of_hasFDerivAt h b).trans ?_
  simp [coordDeriv, mul_assoc]

theorem contDiff_scaledDipole (i : Fin d) (n : ℤ) : ContDiff ℝ ∞ (scaledDipole i n) :=
  contDiff_const.mul ((contDiff_radialDipole i (contDiff_dipoleProfile d)).comp
    (contDiff_const_smul _))

theorem coordDeriv_scaledDipole (i b : Fin d) (n : ℤ) :
    coordDeriv b (scaledDipole i n) = scaledKernel i b n := by
  funext x
  refine (coordDeriv_const_mul_comp_smul
    (contDiff_radialDipole i (contDiff_dipoleProfile d)) _ _ b x).trans ?_
  rw [inv_mul_cancel_right₀ (by positivity)]
  rfl

theorem laplacian_scaledDipole (i : Fin d) (n : ℤ) (x : Vec d) :
    ∑ b, coordDeriv b (coordDeriv b (scaledDipole i n)) x = scaledSource i n x := by
  have h (b : Fin d) : coordDeriv b (coordDeriv b (scaledDipole i n)) x =
      ((3 : ℝ) ^ n) ^ d * (3 : ℝ) ^ n * coordDeriv b (smoothKernel i b) ((3 : ℝ) ^ n • x) := by
    rw [coordDeriv_scaledDipole]
    exact coordDeriv_const_mul_comp_smul (contDiff_smoothKernel i b) _ _ b x
  simp only [h, ← Finset.mul_sum]
  exact congrArg _ (laplacian_radialDipole i (contDiff_dipoleProfile d) _)

theorem scaledDipole_of_ge (i : Fin d) {n : ℤ} {x : Vec d} (h : 1 ≤ (3 : ℝ) ^ n * vecNorm x) :
    scaledDipole i n x = x i * (vecNorm x ^ d)⁻¹ := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hv : vecNorm ((3 : ℝ) ^ n • x) = (3 : ℝ) ^ n * vecNorm x := by
    rw [quad_vecNorm_smul, abs_of_pos h3]
  have h1 : 1 ≤ vecNormSq ((3 : ℝ) ^ n • x) := by
    rw [← vecNorm_sq_eq_vecNormSq, hv]
    exact one_le_pow₀ h
  rw [scaledDipole, radialDipole, dipoleProfile_of_ge h1, rpow_neg_half_vecNormSq, hv, mul_pow,
    Pi.smul_apply, smul_eq_mul]
  field_simp

theorem continuous_scaledSource (i : Fin d) (n : ℤ) : Continuous (scaledSource i n) :=
  continuous_const.mul ((continuous_dipoleSource i).comp (continuous_const_smul _))

theorem scaledSource_of_gt (i : Fin d) {n : ℤ} {x : Vec d} (h : 1 < (3 : ℝ) ^ n * vecNorm x) :
    scaledSource i n x = 0 := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [scaledSource, dipoleSource_of_gt i (by rwa [quad_vecNorm_smul, abs_of_pos h3]), mul_zero]

/-- `|S_n| ≤ C 3^{n(d+1)}`. -/
theorem exists_scaledSource_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (n : ℤ) (x : Vec d),
      |scaledSource i n x| ≤ C * (((3 : ℝ) ^ n) ^ d * (3 : ℝ) ^ n) := by
  have h (i : Fin d) : ∃ C : ℝ, ∀ x, ‖dipoleSource i x‖ ≤ C :=
    (hasCompactSupport_of_vecNorm (R := 1) fun x hx ↦ dipoleSource_of_gt i hx)
      |>.exists_bound_of_continuous (continuous_dipoleSource i)
  choose C hC using h
  refine ⟨1 + ∑ i, |C i|, by positivity, fun i n x ↦ ?_⟩
  have h1 : |C i| ≤ ∑ i, |C i| :=
    Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h2 : |dipoleSource i ((3 : ℝ) ^ n • x)| ≤ 1 + ∑ i, |C i| :=
    (hC i _).trans ((le_abs_self _).trans (h1.trans (le_add_of_nonneg_left zero_le_one)))
  rw [scaledSource, abs_mul, abs_of_pos (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The Laplacian of the truncated dipole pairs with an affine function to `-ω` times the slope. -/
theorem integral_affine_mul_scaledSource (hd : 0 < d) (i : Fin d) (n : ℤ) (c : ℝ) (g : Vec d) :
    ∫ x : Vec d, affineEval c g x * scaledSource i n x = -(newtonSphereArea d * g i) := by
  set t : ℝ := (3 : ℝ) ^ n with ht
  have h3 : 0 < t := by positivity
  have hcs : HasCompactSupport (dipoleSource i) :=
    hasCompactSupport_of_vecNorm (R := 1) fun x hx ↦ dipoleSource_of_gt i hx
  have hc := continuous_dipoleSource i
  let F (w : Vec d) : ℝ := t ^ d * (t * c * dipoleSource i w + ∑ a, g a * (w a * dipoleSource i w))
  have hint (a : Fin d) : Integrable fun w : Vec d ↦ w a * dipoleSource i w :=
    ((continuous_apply a).mul hc).integrable_of_hasCompactSupport hcs.mul_left
  have hF : ∫ w, F w = -(t ^ d * (newtonSphereArea d * g i)) := by
    rw [integral_const_mul, integral_add ((hc.integrable_of_hasCompactSupport hcs).const_mul _)
      (integrable_finsetSum _ fun a _ ↦ (hint a).const_mul _), integral_const_mul,
      integral_dipoleSource, integral_finsetSum _ fun a _ ↦ (hint a).const_mul _]
    simp only [integral_const_mul, integral_coord_mul_dipoleSource hd]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have he : (fun x : Vec d ↦ affineEval c g x * scaledSource i n x) = fun x ↦ F (t • x) := by
    funext x
    have hs : ∑ a, g a * ((t • x) a * dipoleSource i (t • x)) =
        t * vecDot g x * dipoleSource i (t • x) := by
      rw [vecDot, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
    change _ = t ^ d * (t * c * dipoleSource i (t • x) + _)
    rw [hs, affineEval, scaledSource, ← ht]
    ring
  rw [he, Measure.integral_comp_smul, hF, Module.finrank_fin_fun, abs_of_pos (by positivity),
    smul_eq_mul]
  field_simp

/-! ### The test function -/

/-- The difference `v_n - v_1` of two truncations of the dipole. -/
@[expose] noncomputable def readoutTest (i : Fin d) (n : ℤ) (x : Vec d) : ℝ :=
  scaledDipole i n x - scaledDipole i 1 x

theorem contDiff_readoutTest (i : Fin d) (n : ℤ) : ContDiff ℝ ∞ (readoutTest i n) :=
  (contDiff_scaledDipole i n).sub (contDiff_scaledDipole i 1)

private theorem coordDeriv_sub {f g : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (b : Fin d) (x : Vec d) :
    coordDeriv b (fun y ↦ f y - g y) x = coordDeriv b f x - coordDeriv b g x :=
  coordDeriv_eq_of_hasFDerivAt ((hf.differentiable (by simp) x).hasFDerivAt.sub
    (hg.differentiable (by simp) x).hasFDerivAt) b

theorem coordDeriv_readoutTest (i b : Fin d) (n : ℤ) :
    coordDeriv b (readoutTest i n) = fun x ↦ scaledKernel i b n x - scaledKernel i b 1 x := by
  funext x
  refine (coordDeriv_sub (contDiff_scaledDipole i n) (contDiff_scaledDipole i 1) b x).trans ?_
  rw [coordDeriv_scaledDipole, coordDeriv_scaledDipole]

theorem laplacian_readoutTest (i : Fin d) (n : ℤ) (x : Vec d) :
    ∑ b, coordDeriv b (coordDeriv b (readoutTest i n)) x =
      scaledSource i n x - scaledSource i 1 x := by
  rw [← laplacian_scaledDipole, ← laplacian_scaledDipole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coordDeriv_readoutTest]
  simp only [← coordDeriv_scaledDipole]
  exact coordDeriv_sub (contDiff_coordDeriv (contDiff_scaledDipole i n) b)
    (contDiff_coordDeriv (contDiff_scaledDipole i 1) b) b x

/-- The test function is supported in the ball of radius `1/3`, hence in the unit cube. -/
theorem readoutTest_support (i : Fin d) {n : ℤ} (hn : 1 ≤ n) :
    HasCompactSupport (readoutTest i n) ∧ tsupport (readoutTest i n) ⊆ {x | vecNorm x ≤ 1 / 3} := by
  have h0 (x : Vec d) (hx : 1 / 3 < vecNorm x) : readoutTest i n x = 0 := by
    have h1 : 1 ≤ (3 : ℝ) ^ (1 : ℤ) * vecNorm x := by rw [zpow_one]; linarith only [hx]
    have h2 : 1 ≤ (3 : ℝ) ^ n * vecNorm x := h1.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hn) (vecNorm_nonneg _))
    rw [readoutTest, scaledDipole_of_ge i h1, scaledDipole_of_ge i h2, sub_self]
  refine ⟨hasCompactSupport_of_vecNorm h0,
    closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_vecNorm continuous_const)⟩
  exact not_lt.1 fun h ↦ hx (h0 x h)

end QuenchedIntermittency.ShellQuadrupole
