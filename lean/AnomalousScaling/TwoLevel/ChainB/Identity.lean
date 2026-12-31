module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import Homogenization.Sobolev.H1
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.Skew

/-!
# The divergence of the partition forcing

AZ Lemma `l.two.chain`(b), `sections/09-two-levels.tex:128` and `:167`: for `φ ∈ H¹(Ξ)`,
`∇·(j_k ∇φ) = ∇·𝔊_k(φ)` in `Ξ`, for every choice of the constants `c_{k,y}`. The identity is
stated against all test functions in `H¹₀(Ξ)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `∇·(υ_{k,y} j_k) = g_{k,y}` (`09:167`). -/
private theorem chain_skewFieldDiv_bump (j : ShellField d) (k : ℤ) (y : Fin d → ℤ) (x : Vec d) :
    skewFieldDiv (fun z ↦ partitionBump k y z • j z) x = partitionShell j k y x := by
  have hj : ∀ a b, Differentiable ℝ fun z ↦ j z a b := fun a b ↦
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)).contDiff.comp
      (ShellField.contDiff_two j)).differentiable two_ne_zero
  have hv : Differentiable ℝ (partitionBump k y) :=
    (contDiff_partitionBump k y (n := 1)).differentiable one_ne_zero
  funext i
  have h : ∀ b, fderiv ℝ (fun z ↦ partitionBump k y z * j z b i) x (basisVec b) =
      partitionBump k y x * fderiv ℝ (fun z ↦ j z b i) x (basisVec b) -
        j x i b * fderiv ℝ (partitionBump k y) x (basisVec b) := fun b ↦ by
    rw [fderiv_fun_mul (hv x) (hj b i x), add_apply, FunLike.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ShellField.skew_entry j x b i]
    ring
  have hR : partitionShell j k y x i =
      partitionBump k y x * ∑ b, fderiv ℝ (fun z ↦ j z b i) x (basisVec b) -
        ∑ b, j x i b * fderiv ℝ (partitionBump k y) x (basisVec b) := rfl
  rw [hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ h b

/-- **`l.two.chain`(b), the identity** (`09:128`): `∇·(j_k ∇φ) = ∇·𝔊_k(φ)` in `Ξ`, and the same
with any other constants `c y` in place of the means `c_{k,y}(φ)`. -/
theorem two_chain_forcing_div (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ)
    (φ : H1Function (cube z mΞ)) (ψ : H10Function (cube z mΞ)) :
    (∫ x in cube z mΞ, vecDot (matVecMul (j x) (φ.grad x)) (ψ.toH1Function.grad x) =
      ∫ x in cube z mΞ,
        vecDot (partitionForcing j k z mΞ φ.toFun x) (ψ.toH1Function.grad x)) ∧
    ∀ c : (Fin d → ℤ) → ℝ,
      ∫ x in cube z mΞ, vecDot (matVecMul (j x) (φ.grad x)) (ψ.toH1Function.grad x) =
        ∫ x in cube z mΞ,
          vecDot (∑' y, (φ x - c y) • partitionShell j k y x) (ψ.toH1Function.grad x) := by
  suffices H : ∀ c : (Fin d → ℤ) → ℝ,
      ∫ x in cube z mΞ, vecDot (matVecMul (j x) (φ.grad x)) (ψ.toH1Function.grad x) =
        ∫ x in cube z mΞ,
          vecDot (∑' y, (φ x - c y) • partitionShell j k y x) (ψ.toH1Function.grad x) from
    ⟨H _, H⟩
  intro c
  have hΞ : IsOpenBoundedConvexDomain (cube z mΞ) := (isBox_cube z mΞ).isDomain
  have hΞm : MeasurableSet (cube z mΞ) := hΞ.isOpen.measurableSet
  have hΞb : Bornology.IsBounded (cube z mΞ) := (isBox_cube z mΞ).isBounded
  have : IsFiniteMeasure (volume.restrict (cube z mΞ)) :=
    isFiniteMeasure_restrict.2 hΞb.measure_lt_top.ne
  have hbdd : ∀ {f : Vec d → ℝ}, Continuous f → MemLp f ⊤ (volume.restrict (cube z mΞ)) := by
    intro f hf
    obtain ⟨C, hC⟩ := hΞb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hΞm).mono fun x hx ↦ hC x (subset_closure hx))
  obtain ⟨Y, hY⟩ := chain_exists_index k hΞb
  set K : (Fin d → ℤ) → Vec d → Mat d := fun y x ↦ partitionBump k y x • j x with hKdef
  have hjc : ∀ a b, ContDiff ℝ 2 fun x ↦ j x a b := fun a b ↦
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)).contDiff.comp
      (ShellField.contDiff_two j)
  have hK : ∀ y a b, ContDiff ℝ 2 fun x ↦ K y x a b := fun y a b ↦
    (contDiff_partitionBump k y (n := 2)).mul (hjc a b)
  have hskew : ∀ y x, matTranspose (K y x) = -K y x := fun y x ↦ by
    ext a b
    change partitionBump k y x * j x b a = -(partitionBump k y x * j x a b)
    rw [ShellField.skew_entry j x b a, mul_neg]
  have hpair : ∀ F : Vec d → Vec d,
      (∀ i, MemLp (fun x ↦ F x i) 2 (volume.restrict (cube z mΞ))) →
      Integrable (fun x ↦ vecDot (F x) (ψ.toH1Function.grad x))
        (volume.restrict (cube z mΞ)) := fun F hF ↦
    integrable_finsetSum _ fun i _ ↦ (hF i).integrable_mul (ψ.toH1Function.gradMemL2 i)
  have hg : ∀ y, Continuous (partitionShell j k y) := fun y ↦
    (chain_contDiff_partitionShell j k y).continuous
  have hL : ∀ y, Integrable (fun x ↦ vecDot (matVecMul (K y x) (φ.grad x))
      (ψ.toH1Function.grad x)) (volume.restrict (cube z mΞ)) := fun y ↦
    hpair _ fun a ↦ memLp_finsetSum _ fun b _ ↦
      (hbdd (hK y a b).continuous).fun_mul (r := 2) (φ.gradMemL2 b)
  have hRL : ∀ y i, MemLp (fun x ↦ ((φ x - c y) • partitionShell j k y x) i) 2
      (volume.restrict (cube z mΞ)) := fun y i ↦
    MemLp.fun_mul (p := 2) (q := ⊤) (r := 2) (MemLp.sub φ.memL2 (memLp_const (c y)))
      (hbdd ((continuous_apply i).comp (hg y)))
  have hterm : ∀ y, ∫ x in cube z mΞ, vecDot (matVecMul (K y x) (φ.grad x))
        (ψ.toH1Function.grad x) =
      ∫ x in cube z mΞ,
        vecDot ((φ x - c y) • partitionShell j k y x) (ψ.toH1Function.grad x) := fun y ↦ by
    refine (two_skew hΞ (hK y) (hskew y) φ (c y) ψ).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    simp only [hKdef, chain_skewFieldDiv_bump]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hsum := Finset.sum_congr rfl fun y (_ : y ∈ Y) ↦ hterm y
  rw [← integral_finsetSum _ fun y _ ↦ hL y,
    ← integral_finsetSum _ fun y _ ↦ hpair _ (hRL y)] at hsum
  calc ∫ x in cube z mΞ, vecDot (matVecMul (j x) (φ.grad x)) (ψ.toH1Function.grad x)
      = ∫ x in cube z mΞ,
          ∑ y ∈ Y, vecDot (matVecMul (K y x) (φ.grad x)) (ψ.toH1Function.grad x) := by
        refine setIntegral_congr_fun hΞm fun x hx ↦ ?_
        have h1 : ∑ y ∈ Y, partitionBump k y x = 1 := by
          refine ((hasSum_partitionBump k x).unique
            (hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_)).symm
          exact partitionBump_eq_zero fun h ↦ hy ((hY y).2 ⟨x, h, hx⟩)
        have h2 : ∀ y, vecDot (matVecMul (K y x) (φ.grad x)) (ψ.toH1Function.grad x) =
            partitionBump k y x *
              vecDot (matVecMul (j x) (φ.grad x)) (ψ.toH1Function.grad x) := fun y ↦ by
          simp only [hKdef, vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
            Finset.sum_mul, mul_assoc]
        simp only [h2, ← Finset.sum_mul, h1, one_mul]
    _ = ∫ x in cube z mΞ,
          ∑ y ∈ Y, vecDot ((φ x - c y) • partitionShell j k y x) (ψ.toH1Function.grad x) := hsum
    _ = _ := by
        refine setIntegral_congr_fun hΞm fun x hx ↦ ?_
        simp only [chain_tsum_eq_sum j (fun y h ↦ (hY y).2 h) hx]
        simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm

end AnomalousScaling.TwoLevel
