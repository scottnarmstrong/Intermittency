module

public import AnomalousScaling.TwoLevel.Defs.Skew
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.LocalStability.Meas.Solution

/-!
# The two weak equations for the active shell

The skew identity turns the active and outer perturbations into the
forcings `G₁` and `G₂` of `08-separation.tex:99`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel DivergenceFormProcess.Decay

namespace QuenchedIntermittency.Separation

/-- Removing the remaining shifts leaves forcing `G₁`. The difference
`G₁ - G₂` pairs against test gradients exactly as the active matrix field
times the affine slope. -/
theorem qigrowA_active_equations {d : ℕ} {W : Set (Vec d)} (hW : IsOpenBoundedConvexDomain W)
    (a : CoeffField d) (F Fout : Vec d → Mat d)
    (hF : ∀ i j, ContDiff ℝ 2 fun x ↦ F x i j)
    (hFout : ∀ i j, ContDiff ℝ 2 fun x ↦ Fout x i j)
    (hsk : ∀ x, matTranspose (F x) = -F x) (hskout : ∀ x, matTranspose (Fout x) = -Fout x)
    (ha : IsUniformlyElliptic W a) (ha' : IsUniformlyElliptic W (fun x ↦ a x + (F x + Fout x)))
    (u ell : H1Function W) (ξ : Vec d) (hell : ell.grad = fun _ ↦ ξ)
    (hu : IsDivFormWeakSolutionOn (fun x ↦ a x + (F x + Fout x)) W u 0) :
    let c := volumeAverage W u.toFun
    let G₁ := fun x ↦ (u.toFun x - c) • skewFieldDiv (fun x ↦ F x + Fout x) x
    let G₂ := fun x ↦ (u.toFun x - ell.toFun x) • skewFieldDiv F x +
      (u.toFun x - c) • skewFieldDiv Fout x
    IsDivFormWeakSolutionOn a W u G₁ ∧
      ∀ φ : H10Function W, (∫ x in W, vecDot (matVecMul (F x) ξ) (φ.toH1Function.grad x)) =
        ∫ x in W, vecDot (G₁ x - G₂ x) (φ.toH1Function.grad x) := by
  intro c G₁ G₂
  let K := fun x ↦ F x + Fout x
  have hK (i j : Fin d) : ContDiff ℝ 2 fun x ↦ K x i j := (hF i j).add (hFout i j)
  have hKsk (x : Vec d) : matTranspose (K x) = -K x := by
    change (F x + Fout x).transpose = -(F x + Fout x)
    rw [Matrix.transpose_add, show (F x).transpose = -F x from hsk x,
      show (Fout x).transpose = -Fout x from hskout x, neg_add]
  constructor
  · intro φ
    have hfa := compare_memVectorL2_flux ha u.grad_memVectorL2
    have hfull := compare_memVectorL2_flux ha' u.grad_memVectorL2
    have hfK : MemVectorL2 W fun x ↦ matVecMul (K x) (u.grad x) := by
      refine MemLp.ae_eq (.of_forall fun x ↦ ?_) (hfull.sub hfa)
      change matVecMul (a x + K x) (u.grad x) - matVecMul (a x) (u.grad x) = _
      rw [add_matVecMul, add_sub_cancel_left]
    have huφ := hu φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at huφ
    change (∫ x in W, vecDot (matVecMul (a x + K x) (u.grad x)) (φ.toH1Function.grad x)) = 0 at huφ
    simp only [add_matVecMul, vecDot_add_left] at huφ
    rw [integral_add (LocalStability.locMeas_integrable_vecDot hfa φ.toH1Function.grad_memVectorL2)
      (LocalStability.locMeas_integrable_vecDot hfK φ.toH1Function.grad_memVectorL2),
      two_skew hW hK hKsk u c φ] at huφ
    change (∫ x in W, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x)) =
      -(∫ x in W, vecDot (G₁ x) (φ.toH1Function.grad x))
    simp only [G₁, vecDot_smul_left]
    exact eq_neg_of_add_eq_zero_left huφ
  · intro φ
    have hdiv (x : Vec d) : skewFieldDiv K x = skewFieldDiv F x + skewFieldDiv Fout x := by
      ext j
      simp only [skewFieldDiv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change fderiv ℝ (fun y ↦ F y i j + Fout y i j) x (basisVec i) = _
      rw [fderiv_fun_add ((hF i j).differentiable (by norm_num)).differentiableAt
        ((hFout i j).differentiable (by norm_num)).differentiableAt, add_apply]
      rfl
    have hdiff (x : Vec d) : G₁ x - G₂ x = (ell.toFun x - c) • skewFieldDiv F x := by
      dsimp only [G₁, G₂]
      rw [hdiv x]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hs := two_skew hW hF hsk ell c φ
    rw [hell] at hs
    simpa only [hdiff, vecDot_smul_left] using hs

end QuenchedIntermittency.Separation
