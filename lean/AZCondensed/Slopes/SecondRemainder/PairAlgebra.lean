module

public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.harmonicCubeFun
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Model.Series.Realization
import AZCondensed.Model.Solution.SlopeLinearity
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue

/-! Pair realization, invariance under a.e. equality and positive rescaling.
Adapted from `AnomalousScaling/Weighted/Defs/Homogeneity.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ} {U : Set (Vec d)}

theorem exists_harmonicCube_pair (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube z m),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ ∧
      u.grad =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u (0 : VectorL2 (cube z m)) := by
  have := neZero_of_model M
  let V := cube z m
  have hV : IsOpen V ∧ Bornology.IsBounded V :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let a := coeffField M.nu m ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hV.2
  let w := solutionZeroTrace V hV a ha ξ 0
  obtain ⟨ψ, hψ, hψgrad⟩ := Model.exists_h10Function_of_isOpen hV.1 w
  let u := Model.dirichletAffine hV ξ + ψ.toH1Function
  have hfun : u.toFun =ᵐ[volume.restrict V] harmonicCubeFun M z m ω ξ := by
    filter_upwards [ψ.toH1Function.coeFn_toScalarL2] with x hx
    change (Model.dirichletAffine hV ξ).toFun x + ψ.toH1Function.toFun x =
      vecDot ξ x + ZeroTraceSobolev.toL2 w x
    rw [← hψ, hx]
    simp [Model.dirichletAffine, vecDot]
  have hgrad : u.grad =ᵐ[volume.restrict V] harmonicCubeGrad M z m ω ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    change (Model.dirichletAffine hV ξ).grad x + ψ.toH1Function.grad x =
      ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x
    rw [← hψgrad, h₁, h₂]
    simp [Model.dirichletAffine]
    rfl
  refine ⟨u, hfun, hgrad, fun φ ↦ ?_⟩
  have he := (eq_solution_iff V hV a ha ξ 0 w).1 rfl (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function] at he
  have htest : (fun x ↦ hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)
      =ᵐ[volume.restrict V] φ.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  refine (integral_congr_ae ?_).trans (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad, htest] with x hx ht
    rw [hx, ht]
    rfl
  · filter_upwards [htest] with x ht
    rw [ht]

theorem pair_oscillationScaled_congr {f g : Vec d → ℝ} (j : ℤ)
    (h : f =ᵐ[volume.restrict U] g) :
    oscillationScaled j U f = oscillationScaled j U g := by
  have ha : volumeAverage U f = volumeAverage U g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold oscillationScaled
  congr 1
  apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
  filter_upwards [h] with x hx
  rw [hx, ha]

theorem pair_sizeDelta_congr (M : ABKModel d) (j : ℤ) {g f : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] f) :
    sizeDelta M j U g = sizeDelta M j U f := by
  unfold sizeDelta holderHalfSeminorm
  simp only [show ∀ v : Vec d → Vec d, (v =ᵐ[volume.restrict U] g) ↔
    (v =ᵐ[volume.restrict U] f) from fun _ ↦ ⟨(·.trans h), (·.trans h.symm)⟩]

private theorem pair_holderHalfSeminorm_smul_le {t : ℝ} (ht : 0 < t) (g : Vec d → Vec d) :
    holderHalfSeminorm U (t • g) ≤ ENNReal.ofReal t * holderHalfSeminorm U g := by
  have h0 := (ENNReal.ofReal_pos.2 ht).ne'
  conv_rhs => rw [holderHalfSeminorm]
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun v hv ↦ (iInf₂_le (t • v) (hv.fun_comp (t • ·))).trans_eq ?_
  simp only [ENNReal.mul_iSup, Pi.smul_apply, ← smul_sub]
  congr 1 with x
  congr 1 with hx
  congr 1 with y
  congr 1 with hy
  congr 1 with hxy
  rw [← ENNReal.ofReal_mul ht.le, ← mul_div_assoc]
  simp only [Book.Ch02.vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht.le]

theorem pair_sizeDelta_smul (M : ABKModel d) (j : ℤ) {t : ℝ} (ht : 0 < t) (g : Vec d → Vec d) :
    sizeDelta M j U (t • g) = ENNReal.ofReal t * sizeDelta M j U g := by
  have h : holderHalfSeminorm U (t • g) = ENNReal.ofReal t * holderHalfSeminorm U g := by
    refine le_antisymm (pair_holderHalfSeminorm_smul_le ht g) ?_
    have h := pair_holderHalfSeminorm_smul_le (U := U) (inv_pos.2 ht) (t • g)
    rw [inv_smul_smul₀ ht.ne'] at h
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [mul_left_comm, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
      inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]
  simp only [sizeDelta, h, mul_left_comm]

theorem pair_oscillationScaled_smul (j : ℤ) {t : ℝ} (ht : 0 ≤ t) (f : Vec d → ℝ) :
    oscillationScaled j U (fun x ↦ t * f x) = t * oscillationScaled j U f := by
  have hav : volumeAverage U (fun x ↦ t * f x) = t * volumeAverage U f := by
    simp only [volumeAverage, integral_const_mul]
    ring
  have hsq : volumeAverage U (fun x ↦ (t * f x - t * volumeAverage U f) ^ 2) =
      t ^ 2 * volumeAverage U (fun x ↦ (f x - volumeAverage U f) ^ 2) := by
    simp only [← mul_sub, mul_pow, volumeAverage, integral_const_mul]
    ring
  simp only [oscillationScaled, normalizedL2On, hav, hsq]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem pair_weakSolution_smul {a : CoeffField d} {u : H1Function U} {g : VectorL2 U}
    (h : IsDivFormWeakSolutionOn a U u g) (t : ℝ) :
    IsDivFormWeakSolutionOn a U (t • u) ((t • g : VectorL2 U) : Vec d → Vec d) := by
  intro φ
  have hL : (fun x ↦ vecDot (matVecMul (a x) ((t • u).grad x)) (φ.toH1Function.grad x)) =
      fun x ↦ t * vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := by
    funext x
    rw [H1Function.smul_grad]
    change dotProduct ((a x).mulVec (t • u.grad x)) _ = _
    rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    rfl
  have hR : (fun x ↦ vecDot ((t • g) x) (φ.toH1Function.grad x))
      =ᵐ[volume.restrict U] fun x ↦ t * vecDot (g x) (φ.toH1Function.grad x) := by
    filter_upwards [Lp.coeFn_smul t g] with x hx
    rw [hx, Pi.smul_apply]
    exact smul_dotProduct _ _ _
  change (∫ x in U, vecDot (matVecMul (a x) ((t • u).grad x)) (φ.toH1Function.grad x)) =
    -(∫ x in U, vecDot ((t • g : VectorL2 U) x) (φ.toH1Function.grad x))
  rw [hL, integral_const_mul, integral_congr_ae hR, integral_const_mul, h φ, mul_neg]

theorem pair_normalizedSize_smul (M : ABKModel d) (j : ℤ) {t : ℝ} (ht : 0 < t)
    (u : H1Function U) (g : VectorL2 U) :
    normalizedSize M j U (t • u) (t • g) = ENNReal.ofReal t * normalizedSize M j U u g := by
  unfold normalizedSize
  rw [H1Function.smul_toFun, pair_oscillationScaled_smul j ht.le, ENNReal.ofReal_mul ht.le,
    pair_sizeDelta_congr M j (Lp.coeFn_smul t g), pair_sizeDelta_smul M j ht, mul_add]

end AZCondensed.Slopes
