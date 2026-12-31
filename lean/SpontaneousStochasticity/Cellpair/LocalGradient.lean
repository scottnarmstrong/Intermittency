module

public import SpontaneousStochasticity.Cellpair.GradientMean
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Homogenization.Besov.Poincare.Projection
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # The unnormalized gradient estimate on unions of cells -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

/-- At each depth, the estimate holds on any union of the open cells at that
depth. The two coefficients retain the distinct energy and divergence powers. -/
theorem sqrt_integral_cellpair_local_gradient_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hcost : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
        K * cubeScaleFactor R ^ (-a))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
    (n : ℕ) (S : Finset (Homogenization.TriadicCube d)) (hS : S ⊆ descendantsAtDepth Q n) :
    let U := ⋃ R ∈ S, openCubeSet R
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    Real.sqrt (∫ x in U, ‖HilbertVec.ofVec (cubeProjectionVec Q n v.grad x)‖ ^ 2) ≤
      Real.sqrt K * r ^ (-a / 2) * Real.sqrt (∫ x in U,
        doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
      (Real.sqrt (d : ℝ) * K * r ^ (1 - a)) * Real.sqrt (∫ x in U, (j.1.2 x) ^ 2) := by
  let U := ⋃ R ∈ S, openCubeSet R
  let C (R : Homogenization.TriadicCube d) := anchoredCellCoeff hgamma k (cubeDomain R) ν reverse
  let r := cubeScaleFactor Q / (3 : ℝ) ^ n
  let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let E := doubledBlockPairingIntegrand (cubeDomain Q) (C Q) Z Z
  let D (x : Vec d) := (j.1.2 x) ^ 2
  let B (x : Vec d) := ‖HilbertVec.ofVec (cubeProjectionVec Q n v.grad x)‖ ^ 2
  let E₁ := Real.sqrt K * r ^ (-a / 2)
  let D₁ := Real.sqrt (d : ℝ) * K * r ^ (1 - a)
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  have he : 0 ≤ E₁ := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr.le _)
  have hd : 0 ≤ D₁ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hK))
    (Real.rpow_nonneg hr.le _)
  have hdis : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hn => (pairwiseDisjoint_descendantsAtDepth Q n (hS hR) (hS hT) hn).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have hsplit {f : Vec d → ℝ} (hf : ∀ R ∈ S, IntegrableOn f (openCubeSet R) volume) :
      ∫ x in U, f x = ∑ R ∈ S, ∫ x in openCubeSet R, f x :=
    integral_biUnion_finset S (fun R _ => measurableSet_openCubeSet R) hdis hf
  have hJ : MemVectorL2 (openCubeSet Q) Z.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp j.1.1)
  have hE : IntegrableOn E (openCubeSet Q) volume :=
    integrableOn_doubledBlockPairingIntegrand (C Q) v.grad_memVectorL2 hJ v.grad_memVectorL2 hJ
  have hD : IntegrableOn D (openCubeSet Q) volume := (Lp.memLp j.1.2).integrable_sq
  let p (R : Homogenization.TriadicCube d) :=
    Real.sqrt (cubeVolume R) * ‖HilbertVec.ofVec (averageVec (cubeDomain R) v.grad)‖
  let e (R : Homogenization.TriadicCube d) := E₁ * Real.sqrt (∫ x in openCubeSet R, E x)
  let g (R : Homogenization.TriadicCube d) := D₁ * Real.sqrt (∫ x in openCubeSet R, D x)
  have hE0 {R : Homogenization.TriadicCube d} (hR : R ∈ S) : 0 ≤ ∫ x in openCubeSet R, E x :=
    integral_nonneg_of_ae (((C Q).aeElliptic.mono fun x hx =>
      blockMatrixOfCoeff_quadratic_nonneg hx (Z.eval x)).filter_mono
        (ae_mono (Measure.restrict_mono (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)) le_rfl)))
  have hp0 (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      Set.EqOn B (fun _ => ‖HilbertVec.ofVec (averageVec (cubeDomain R) v.grad)‖ ^ 2)
        (openCubeSet R) := by
    intro x hx
    dsimp only [B]
    rw [cubeProjectionVec_eq_openCell_average (hS hR) v.grad hx]
    rfl
  have hB (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      IntegrableOn B (openCubeSet R) volume := by
    let : Fact (volume (openCubeSet R) < ⊤) := ⟨volume_openCubeSet_lt_top R⟩
    have hi : IntegrableOn (fun _ => ‖HilbertVec.ofVec (averageVec (cubeDomain R) v.grad)‖ ^ 2)
        (openCubeSet R) volume := integrable_const _
    exact hi.congr_fun (hp0 R hR).symm (measurableSet_openCubeSet R)
  have hp (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      ∫ x in openCubeSet R, B x = (p R) ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_openCubeSet R) (hp0 R hR), integral_const,
      smul_eq_mul, Measure.real, Measure.restrict_apply_univ, volume_openCubeSet_toReal]
    dsimp only [p]
    rw [mul_pow, Real.sq_sqrt (cubeVolume_pos R).le]
  have hcell (R : Homogenization.TriadicCube d) (hR : R ∈ S) : p R ≤ e R + g R := by
    have hRQ := openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)
    let w := v.restrict (isOpen_openCubeSet R) hRQ
    obtain ⟨jR, hq, hg⟩ := exists_cellpair_current_restriction (V := ⟨openCubeSet R, isOpen_openCubeSet R⟩) hRQ j
    let ZR : DoubledField d := ⟨w.grad, fun x i => jR.1.1 x i⟩
    have hER : (∫ x in openCubeSet R, doubledBlockPairingIntegrand
      (cubeDomain R) (C R) ZR ZR x) = ∫ x in openCubeSet R, E x := by
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      have haeq : (C R).toCoeffField x = (C Q).toCoeffField x := by
        simp only [C, anchoredCellCoeff_apply]
      have hZ : ZR.eval x = Z.eval x := by
        change (v.grad x, fun i => jR.1.1 x i) = (v.grad x, fun i => j.1.1 x i)
        exact congrArg (fun y : HilbertVec d => (v.grad x, y.toVec)) hx
      change blockVecDot (ZR.eval x)
        (blockMatVecMul (blockMatrixOfCoeff ((C R).toCoeffField x)) (ZR.eval x)) = _
      rw [hZ, haeq]
      rfl
    have hDR : (∫ x in openCubeSet R, (jR.1.2 x) ^ 2) = ∫ x in openCubeSet R, D x :=
      integral_congr_ae (hg.mono fun _ hx => congrArg (· ^ (2 : ℕ)) hx)
    have h := sqrt_volume_mul_norm_cellpair_gradient_mean_le hgamma k R ν reverse hK ha ha'
      (fun l T hT => hcost (n + l) T (mem_descendantsAtDepth_add (hS hR) hT)) w jR
    change p R ≤ Real.sqrt K * cubeScaleFactor R ^ (-a / 2) *
      Real.sqrt (∫ x in openCubeSet R, doubledBlockPairingIntegrand
        (cubeDomain R) (C R) ZR ZR x) +
      (Real.sqrt (d : ℝ) * K * cubeScaleFactor R ^ (1 - a)) *
        Real.sqrt (∫ x in openCubeSet R, (jR.1.2 x) ^ 2) at h
    rw [hER, hDR, cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth (hS hR)] at h
    exact h
  have hm := cellpair_sqrt_sum_sq_le S p e g (fun R _ => by positivity [p]) hcell
  change Real.sqrt (∫ x in U, B x) ≤
    E₁ * Real.sqrt (∫ x in U, E x) + D₁ * Real.sqrt (∫ x in U, D x)
  rw [hsplit hB, hsplit (fun R hR => hE.mono_set (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR))),
    hsplit (fun R hR => hD.mono_set (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)))]
  have heSq (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      (e R) ^ 2 = E₁ ^ 2 * ∫ x in openCubeSet R, E x := by
    dsimp only [e]
    rw [mul_pow, Real.sq_sqrt (hE0 hR)]
  have hgSq (R : Homogenization.TriadicCube d) :
      (g R) ^ 2 = D₁ ^ 2 * ∫ x in openCubeSet R, D x := by
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (j.1.2 x)))]
  rw [Finset.sum_congr rfl hp]
  rw [Finset.sum_congr rfl heSq, Finset.sum_congr rfl (fun R _ => hgSq R),
    ← Finset.mul_sum, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg E₁), Real.sqrt_mul (sq_nonneg D₁),
    Real.sqrt_sq he, Real.sqrt_sq hd] at hm
  exact hm

end SpontaneousStochasticity.Cellpair
