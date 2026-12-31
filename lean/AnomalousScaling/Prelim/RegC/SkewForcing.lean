module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.Sobolev.WeakDerivatives
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AnomalousScaling.Prelim.Perturb.WeakDerivative
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section4.Provider.Homogenization.HomMollifyLipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Skew divergence as localized forcing

The choice of `Z` for `f = ∇·q` in AZ Lemma `l.pre.regularity` (c),
sections/05-preliminaries.tex:329.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open DivergenceFormProcess.Decay
open Algsuperdiff.Frozen.Section24 (matrixDerivativeNorm matrixSecondDerivativeNorm)
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (vecNorm_le_sqrt_dim_mul_norm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem regC_abs_sum_le {b : ℝ} {a : Fin d → ℝ} (ha : ∀ i, |a i| ≤ b) :
    |∑ i, a i| ≤ (d : ℝ) * b := by
  calc
    _ ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, b := Finset.sum_le_sum fun i _ ↦ ha i
    _ = _ := by simp

/-- The two derivative bounds for a skew field supply the (W^{1,∞}) forcing
data with the stated `d^(3/2)` factor. `Fq` and `Dq` are upper bounds for
the respective essential suprema. -/
theorem regularity_skewDiv_forcing_data [NeZero d] {W : Set (Vec d)} (hW : IsOpen W)
    {q : Vec d → Mat d} (hq : IsSkewW2Infty W q)
    {Fq Dq : ℝ} (hFq : 0 ≤ Fq) (hDq : 0 ≤ Dq)
    (hF : ∀ᵐ x ∂volume.restrict W, matrixDerivativeNorm (fderiv ℝ q x) ≤ Fq)
    (hD : ∀ᵐ x ∂volume.restrict W, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ q) x) ≤ Dq)
    (γ : ℝ) (l : ℤ) :
    let f := skewFieldDiv q
    let G : Vec d → Mat d :=
      fun x j k ↦ ∑ i, fderiv ℝ (fderiv ℝ q) x (basisVec k) (basisVec i) i j
    let B := (d : ℝ) ^ (3 / 2 : ℝ)
    let Z := B * (3 : ℝ) ^ (-(γ * l)) *
      ((3 : ℝ) ^ (l : ℝ) * Fq + (3 : ℝ) ^ (2 * l : ℝ) * Dq)
    AEStronglyMeasurable f (volume.restrict W) ∧
      (∀ k j, AEStronglyMeasurable (fun x ↦ G x j k) (volume.restrict W)) ∧
      (∀ k j, HasWeakPartialDerivOn W k (fun x ↦ f x j) (fun x ↦ G x j k)) ∧
      (∀ᵐ x ∂volume.restrict W, vecNorm (f x) ≤ B * Fq) ∧
      (∀ᵐ x ∂volume.restrict W, matrixOperatorNorm (G x) ≤ B * Dq) ∧
      (3 : ℝ) ^ (l : ℝ) * (B * Fq) + (3 : ℝ) ^ (2 * l : ℝ) * (B * Dq) ≤
        (3 : ℝ) ^ (γ * l) * Z := by
  obtain ⟨_, hqdiff, L, hLip⟩ := hq
  let entry (i j : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) i)
  let trace (j : Fin d) : (Vec d →L[ℝ] Mat d) →L[ℝ] ℝ :=
    ∑ i, (entry i j).comp (ContinuousLinearMap.apply ℝ (Mat d) (basisVec i))
  have htrace (j : Fin d) (D : Vec d →L[ℝ] Mat d) :
      trace j D = ∑ i, D (basisVec i) i j := by
    dsimp only [trace]
    rw [sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hEq (j : Fin d) :
      Set.EqOn (fun x ↦ trace j (fderiv ℝ q x)) (fun x ↦ skewFieldDiv q x j) W := by
    intro x hx
    change trace j (fderiv ℝ q x) = skewFieldDiv q x j
    rw [htrace, skewFieldDiv_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (DFunLike.congr_fun
      (((entry i j).hasFDerivAt.comp x (hqdiff x hx).hasFDerivAt).fderiv) (basisVec i)).symm
  have hcont : ContinuousOn (skewFieldDiv q) W := by
    apply continuousOn_pi.2
    intro j
    exact (((trace j).continuous.comp_continuousOn hLip.continuousOn).congr (hEq j).symm)
  have hdiff : ∀ᵐ x ∂volume.restrict W, DifferentiableAt ℝ (fderiv ℝ q) x := by
    let : FiniteDimensional ℝ (Mat d) := by
      change FiniteDimensional ℝ (Fin d → Fin d → ℝ)
      infer_instance
    have hfd : FiniteDimensional ℝ (Vec d →L[ℝ] Mat d) :=
      ContinuousLinearMap.finiteDimensional
    filter_upwards [@LipschitzOnWith.ae_differentiableWithinAt (Vec d) _ _ _ _
      (Vec d →L[ℝ] Mat d) _ _ L W volume _ hfd _ (fderiv ℝ q) hLip hW.measurableSet,
      ae_restrict_mem hW.measurableSet] with x hx hxW
    exact hx.differentiableAt (hW.mem_nhds hxW)
  intro f G B Z
  have hderiv (k j : Fin d) : HasWeakPartialDerivOn W k (fun x ↦ f x j) (fun x ↦ G x j k) ∧
      MemLp (fun x ↦ G x j k) ∞ (volume.restrict W) := by
    have hL := (trace j).lipschitzWith.comp_lipschitzOnWith hLip
    have hp := weakPartialDeriv_memLp_of_lipschitzOnWith hW hL k
    have he : (fun x ↦ fderiv ℝ (fun y ↦ trace j (fderiv ℝ q y)) x (basisVec k)) =ᵐ[volume.restrict W]
        fun x ↦ G x j k := by
      filter_upwards [hdiff] with x hx
      exact (DFunLike.congr_fun
        (((trace j).hasFDerivAt.comp x hx.hasFDerivAt).fderiv) (basisVec k)).trans (htrace j _)
    refine ⟨?_, (memLp_congr_ae he).1 hp.2⟩
    intro φ hφs hφc hφW
    calc
      _ = ∫ x in W, trace j (fderiv ℝ q x) * fderiv ℝ φ x (basisVec k) :=
        integral_congr_ae ((ae_restrict_mem hW.measurableSet).mono fun x hx ↦
          congrArg (· * fderiv ℝ φ x (basisVec k)) ((hEq j hx).symm))
      _ = _ := (hp.1 φ hφs hφc hφW).trans (congrArg Neg.neg
        (integral_congr_ae (he.mono fun x hx ↦ congrArg (· * φ x) hx)))
  have hB : B = Real.sqrt (d : ℝ) * d := by
    dsimp [B]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)),
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  refine ⟨(hcont.aemeasurable hW.measurableSet).aestronglyMeasurable,
    fun k j ↦ (hderiv k j).2.aestronglyMeasurable, fun k j ↦ (hderiv k j).1, ?_, ?_, ?_⟩
  · filter_upwards [hF, ae_restrict_mem hW.measurableSet] with x hx hxW
    have hb : ‖f x‖ ≤ (d : ℝ) * Fq :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
        have he : trace j (fderiv ℝ q x) = f x j := hEq j hxW
        rw [Real.norm_eq_abs, ← he, htrace]
        exact regC_abs_sum_le fun i ↦
          (abs_entry_apply_le_matrixDerivativeNorm _ i i j).trans hx
    calc
      _ ≤ Real.sqrt (d : ℝ) * ‖f x‖ := vecNorm_le_sqrt_dim_mul_norm _
      _ ≤ Real.sqrt (d : ℝ) * ((d : ℝ) * Fq) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ = B * Fq := by rw [hB, mul_assoc]
  · filter_upwards [hD] with x hx
    let H := fderiv ℝ (fderiv ℝ q) x
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (G x)‖ ≤ B * Dq
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by dsimp only [B]; positivity) ?_
    intro w hw
    let v : Vec d := WithLp.ofLp w
    have hv : vecNorm v ≤ 1 := by simpa [vecNorm, v] using hw.le
    have hw' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (G x) w‖ =
        vecNorm (matVecMul (G x) v) := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (G x) (WithLp.toLp 2 v)‖ = _
      rw [Matrix.toEuclideanCLM_toLp]
      rfl
    rw [hw']
    have hcomp (j : Fin d) : matVecMul (G x) v j = trace j (H v) := by
      let T := (trace j).comp H
      change (∑ k, G x j k * v k) = T v
      conv_rhs => rw [Algsuperdiff.Section4.Provider.Homogenization.eq_sum_smul_basisVec v]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have h : T (basisVec k) = G x j k := htrace j _
        rw [h, mul_comm]
    have hb : ‖matVecMul (G x) v‖ ≤ (d : ℝ) * Dq :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
        rw [Real.norm_eq_abs, hcomp, htrace]
        exact regC_abs_sum_le fun i ↦
          (abs_entry_apply_le_matrixDerivativeNorm _ i i j).trans
            ((matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm H v hv).trans hx)
    calc
      _ ≤ Real.sqrt (d : ℝ) * ‖matVecMul (G x) v‖ := vecNorm_le_sqrt_dim_mul_norm _
      _ ≤ Real.sqrt (d : ℝ) * ((d : ℝ) * Dq) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ = B * Dq := by rw [hB, mul_assoc]
  · have hscale : (3 : ℝ) ^ (γ * l) * (3 : ℝ) ^ (-(γ * l)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
    apply le_of_eq
    dsimp only [Z]
    linear_combination
      (-B * ((3 : ℝ) ^ (l : ℝ) * Fq + (3 : ℝ) ^ (2 * l : ℝ) * Dq)) * hscale

end AnomalousScaling.Prelim
