module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.lambdaS
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Lengths.Gen.Covariance
import MatrixChaos.Lengths.Gen.Generator
import MatrixChaos.Lengths.Law.Brownian
import MatrixChaos.Lengths.Gen.Moments
import MatrixChaos.Lengths.Law.ProductMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proof of `MatrixChaos.integral_wedgeNorm_leftBrownian`.

Lemma 9.2 without Itô's formula: the mean area is multiplicative in time (restart and orthogonal
invariance), and its small-time expansion is the second-order term of the Euler limit. The
general-covariance remainder bound and the multiplicativity of volume moments are public lemmas of
`Lengths`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Provider

open MatrixChaos.Lengths MatrixChaos.Gaussian

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The covariance of two matrix coefficients under the isotropic tensor. -/
private theorem wedge2_integral_dot_mul_dot {Y : Ω → Matrix (Fin d) (Fin d) ℝ} {s o : ℝ}
    (h : HasCov P Y (isoTensor d s o)) (u v w z : Fin d → ℝ) :
    ∫ ω, (u ⬝ᵥ (Y ω *ᵥ v)) * (w ⬝ᵥ (Y ω *ᵥ z)) ∂P =
      (lambdaS d s + lambdaOmega d o) / 2 * ((u ⬝ᵥ w) * (v ⬝ᵥ z)) +
      (lambdaS d s - lambdaOmega d o) / 2 * ((u ⬝ᵥ z) * (v ⬝ᵥ w)) -
      lambdaS d s / d * (u ⬝ᵥ v) * (w ⬝ᵥ z) := by
  have hc := sum_mul_isoTensor (σS2 := s) (σΩ2 := o) (vecMulVec u v) (vecMulVec w z)
  have h₁ : (∑ i, ∑ j, vecMulVec u v i j * vecMulVec w z i j) = (u ⬝ᵥ w) * (v ⬝ᵥ z) := by
    simp only [vecMulVec_apply, dotProduct, Finset.sum_mul_sum, mul_mul_mul_comm]
  have h₂ : (∑ i, ∑ j, vecMulVec u v i j * vecMulVec w z j i) = (u ⬝ᵥ z) * (v ⬝ᵥ w) := by
    simp only [vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h₁, h₂] at hc
  simp only [vecMulVec_apply] at hc
  rw [integral_dot_mulVec_mul_of_hasCov h]
  simp only [dotProduct] at hc ⊢
  rw [← hc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The expected second-order term of the area spanned by an orthonormal pair. -/
private theorem wedge2_integral_volumeBilinear (hd : 2 ≤ d)
    {Y : Ω → Matrix (Fin d) (Fin d) ℝ} {s o : ℝ} (hs : 0 ≤ s) (ho : 0 ≤ o)
    (h : HasCov P Y (isoTensor d s o)) {e : Fin 2 → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    ∫ ω, volumeBilinear e 1 (Matrix.of.symm (Y ω)) (Matrix.of.symm (Y ω)) ∂P =
      tensorC s o - 2 * lambdaS d s := by
  let m := fun a b ω => e a ⬝ᵥ (Y ω *ᵥ e b)
  let q := fun a ω => (1 / 2 : ℝ) * ((Y ω *ᵥ e a) ⬝ᵥ (Y ω *ᵥ e a)) +
    (1 * (1 - 2) / 2) * m a a ω ^ 2
  have hsplit (ω : Ω) :
      volumeBilinear e 1 (Matrix.of.symm (Y ω)) (Matrix.of.symm (Y ω)) =
        q 0 ω + q 1 ω -
          (1 / 2) * (m 0 1 ω * m 0 1 ω + m 0 1 ω * m 1 0 ω * 2 + m 1 0 ω * m 1 0 ω) +
          m 0 0 ω * m 1 1 ω := by
    rw [volumeBilinear_apply_diag]
    simp only [Equiv.apply_symm_apply, Fin.sum_univ_two, q, m]
    ring
  have hq (a : Fin 2) : Integrable (q a) P ∧ ∫ ω, q a ω ∂P = tensorAExp d s o 1 :=
    integral_length_quadratic_of_isoTensor hd hs ho h (e a) ((he a a).trans (ite_eq_left rfl)) 1
  have hm (a b f g : Fin 2) : Integrable (fun ω => m a b ω * m f g ω) P :=
    (memLp_dot_mulVec h (e a) (e b)).integrable_mul (memLp_dot_mulVec h (e f) (e g))
  have h₁ : Integrable (fun ω => q 0 ω + q 1 ω) P := (hq 0).1.add (hq 1).1
  have h₂ : Integrable (fun ω => m 0 1 ω * m 0 1 ω + m 0 1 ω * m 1 0 ω * 2) P :=
    (hm 0 1 0 1).add ((hm 0 1 1 0).mul_const 2)
  have h₃ : Integrable
      (fun ω => m 0 1 ω * m 0 1 ω + m 0 1 ω * m 1 0 ω * 2 + m 1 0 ω * m 1 0 ω) P :=
    h₂.add (hm 1 0 1 0)
  have h₄ : Integrable (fun ω => q 0 ω + q 1 ω -
      (1 / 2) * (m 0 1 ω * m 0 1 ω + m 0 1 ω * m 1 0 ω * 2 + m 1 0 ω * m 1 0 ω)) P :=
    h₁.sub (h₃.const_mul _)
  simp_rw [hsplit]
  rw [integral_add h₄ (hm 0 0 1 1), integral_sub h₁ (h₃.const_mul _), integral_const_mul,
    integral_add (hq 0).1 (hq 1).1, integral_add h₂ (hm 1 0 1 0),
    integral_add (hm 0 1 0 1) ((hm 0 1 1 0).mul_const 2), integral_mul_const,
    (hq 0).2, (hq 1).2]
  simp only [m, wedge2_integral_dot_mul_dot h, he, Fin.isValue, ite_true, zero_ne_one, one_ne_zero,
    ite_false]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD₁ : (d : ℝ) - 1 ≠ 0 := (show 0 < (d : ℝ) - 1 by linarith).ne'
  have hD₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  have hD : (d : ℝ) ≠ 0 := by positivity
  simp only [tensorAExp, tensorA, tensorB, tensorC, lambdaS, lambdaOmega]
  field_simp
  ring

theorem integral_wedgeNorm_leftBrownian
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ} (_hβ : β ≠ 0) {e : Fin 2 → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (t : ℝ≥0) :
    Integrable (fun ω => wedgeNorm fun a => leftBrownian hG β t ω *ᵥ e a) P ∧
      ∫ ω, wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ e a) ∂P =
        Real.exp ((tensorC σS2 σΩ2 - 2 * lambdaS d σS2) * β ^ 2 * t) := by
  let Z := fun (u : ℝ≥0) ω => wedgeNorm (fun a => leftBrownian hG β u ω *ᵥ e a) ^ (1 : ℝ)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hZ (u : ℝ≥0) : AEMeasurable (Z u) P :=
    ((measurable_wedgeNorm_rpow_mulVec e 1).comp
      (leftBrownian hG β u).measurable).aemeasurable
  obtain ⟨C, -, hC⟩ := exists_leftBrownian_volume_remainder_le hd hG β e he 1
  have H := integrable_eq_exp_of_lintegral_mul (P := P) (Z := Z)
    (a := β ^ 2 * (tensorC σS2 σΩ2 - 2 * lambdaS d σS2)) (C := C) hZ
    (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (fun s u => lintegral_wedgeNorm_rpow_leftBrownian_add hd hG β hd he 1 s u)
    (fun u hu => by
      obtain ⟨hI, hb⟩ := hC u hu
      refine ⟨hI, ?_⟩
      have hr : 0 ≤ β ^ 2 * (u : ℝ) := by positivity
      have hcov := hasCov_brownian_smul hG β u
      rw [wedge2_integral_volumeBilinear hd (mul_nonneg hr hS.le) (mul_nonneg hr hΩ) hcov he]
        at hb
      have hscale : tensorC (β ^ 2 * u * σS2) (β ^ 2 * u * σΩ2) -
            2 * lambdaS d (β ^ 2 * u * σS2) =
          u * (β ^ 2 * (tensorC σS2 σΩ2 - 2 * lambdaS d σS2)) := by
        simp only [tensorC, lambdaS]
        ring
      rwa [hscale] at hb) t
  simp only [Z, Real.rpow_one] at H
  refine ⟨H.1, H.2.trans (congrArg Real.exp ?_)⟩
  ring

end MatrixChaos.Provider
