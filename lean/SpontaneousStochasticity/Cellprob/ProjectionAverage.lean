module

public import SpontaneousStochasticity.Cellprob.CellAverage
public import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Cellpair.CurrentRestriction
import SpontaneousStochasticity.Cellpair.FiniteMinkowski
import Homogenization.Besov.Poincare.Projection
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # The unnormalized paired-current estimate on unions of cells

Use the finite-cell summation from `Cellpair.LocalGradient` on the doubled
Euclidean carrier, summing the energy and divergence terms separately.
-/

public section

namespace SpontaneousStochasticity.Cellprob

open Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

/-- At each depth, the estimate holds on any union of the open cells at that
depth. The two coefficients retain the distinct energy and divergence powers. -/
theorem sqrt_integral_cellprob_pair_projection_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    {K : ℝ} (hK : 1 ≤ K)
    (hmat : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse))‖ ≤
        K * cubeScaleFactor R ^ (-1 / 2 : ℝ))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
    (n : ℕ) (S : Finset (Homogenization.TriadicCube d)) (hS : S ⊆ descendantsAtDepth Q n) :
    let U := ⋃ R ∈ S, openCubeSet R
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    Real.sqrt (∫ x in U, ‖HilbertBlockVec.ofBlockVec
      (cubeProjectionVec Q n v.grad x, cubeProjectionVec Q n Z.flux x)‖ ^ 2) ≤
      Real.sqrt K * r ^ (-1 / 4 : ℝ) * Real.sqrt (∫ x in U,
        doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
      (Real.sqrt (d : ℝ) * K * r ^ (1 / 2 : ℝ)) * Real.sqrt (∫ x in U, (j.1.2 x) ^ 2) := by
  let U := ⋃ R ∈ S, openCubeSet R
  let C (R : Homogenization.TriadicCube d) := anchoredCellCoeff hgamma k (cubeDomain R) ν reverse
  let r := cubeScaleFactor Q / (3 : ℝ) ^ n
  let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let E := doubledBlockPairingIntegrand (cubeDomain Q) (C Q) Z Z
  let D (x : Vec d) := (j.1.2 x) ^ 2
  let B (x : Vec d) := ‖HilbertBlockVec.ofBlockVec
      (cubeProjectionVec Q n v.grad x, cubeProjectionVec Q n Z.flux x)‖ ^ 2
  let E₁ := Real.sqrt K * r ^ (-1 / 4 : ℝ)
  let D₁ := Real.sqrt (d : ℝ) * K * r ^ (1 / 2 : ℝ)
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
    Real.sqrt (cubeVolume R) * ‖HilbertBlockVec.ofBlockVec
      (averageVec (cubeDomain R) v.grad, averageVec (cubeDomain R) Z.flux)‖
  let e (R : Homogenization.TriadicCube d) := E₁ * Real.sqrt (∫ x in openCubeSet R, E x)
  let g (R : Homogenization.TriadicCube d) := D₁ * Real.sqrt (∫ x in openCubeSet R, D x)
  have hE0 {R : Homogenization.TriadicCube d} (hR : R ∈ S) : 0 ≤ ∫ x in openCubeSet R, E x :=
    integral_nonneg_of_ae (((C Q).aeElliptic.mono fun x hx =>
      blockMatrixOfCoeff_quadratic_nonneg hx (Z.eval x)).filter_mono
        (ae_mono (Measure.restrict_mono (openCubeSet_subset_of_mem_descendantsAtDepth (hS hR)) le_rfl)))
  have hp0 (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      Set.EqOn B (fun _ => ‖HilbertBlockVec.ofBlockVec
      (averageVec (cubeDomain R) v.grad, averageVec (cubeDomain R) Z.flux)‖ ^ 2)
        (openCubeSet R) := by
    intro x hx
    dsimp only [B]
    rw [cubeProjectionVec_eq_openCell_average (hS hR) v.grad hx,
      cubeProjectionVec_eq_openCell_average (hS hR) Z.flux hx]
    rfl
  have hB (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      IntegrableOn B (openCubeSet R) volume := by
    let : Fact (volume (openCubeSet R) < ⊤) := ⟨volume_openCubeSet_lt_top R⟩
    have hi : IntegrableOn (fun _ => ‖HilbertBlockVec.ofBlockVec
      (averageVec (cubeDomain R) v.grad, averageVec (cubeDomain R) Z.flux)‖ ^ 2)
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
    have h := cellAverage_pair_le hgamma k R ν reverse hK
      (fun l T hT => hmat (n + l) T (mem_descendantsAtDepth_add (hS hR) hT)) w jR
    let V := cubeVolume R
    have hV : 0 < Real.sqrt V := Real.sqrt_pos.mpr (cubeVolume_pos R)
    have hmean : averageVec (cubeDomain R) ZR.flux = averageVec (cubeDomain R) Z.flux := by
      funext i
      unfold averageVec Book.Ch02.average
      exact congrArg ((volume (openCubeSet R)).toReal⁻¹ * ·)
        (integral_congr_ae (hq.mono fun _ hx => congrArg (fun y : HilbertVec d => y.toVec i) hx))
    change ‖HilbertBlockVec.ofBlockVec (averageVec (cubeDomain R) v.grad,
        averageVec (cubeDomain R) ZR.flux)‖ ≤
      Real.sqrt K * cubeScaleFactor R ^ (-1 / 4 : ℝ) *
        Real.sqrt ((volume (openCubeSet R)).toReal⁻¹ *
          ∫ x in openCubeSet R, doubledBlockPairingIntegrand (cubeDomain R) (C R) ZR ZR x) +
      (Real.sqrt (d : ℝ) * K * cubeScaleFactor R ^ (1 / 2 : ℝ)) *
        Real.sqrt ((volume (openCubeSet R)).toReal⁻¹ * ∫ x in openCubeSet R, (jR.1.2 x) ^ 2) at h
    rw [hmean, hER, hDR, volume_openCubeSet_toReal,
      cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth (hS hR),
      Real.sqrt_mul (inv_nonneg.mpr (cubeVolume_pos R).le),
      Real.sqrt_mul (inv_nonneg.mpr (cubeVolume_pos R).le), Real.sqrt_inv] at h
    refine (mul_le_mul_of_nonneg_left h hV.le).trans_eq ?_
    change Real.sqrt V * (E₁ * ((Real.sqrt V)⁻¹ * _) +
      D₁ * ((Real.sqrt V)⁻¹ * _)) = _
    dsimp only [e, g]
    field_simp [hV.ne']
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

/-- The projection on the full cube, with the dimension factor of the
source display. The energy and load are integrated with Lebesgue measure. -/
theorem cellprob_currentProjection_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) (reverse : Bool)
    {K : ℝ} (hK : (d : ℝ) ^ 2 ≤ K)
    (hmat : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
      (d : ℝ) ^ 2 *
        ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain R)
          (anchoredCellCoeff hg k (cubeDomain R) nu reverse))‖ ≤
        K * cubeScaleFactor R ^ (-1 / 2 : ℝ))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
    (n : ℕ) :
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    Real.sqrt (∫ x in openCubeSet Q, ‖HilbertBlockVec.ofBlockVec
      (cubeProjectionVec Q n v.grad x, cubeProjectionVec Q n Z.flux x)‖ ^ 2) ≤
      (d : ℝ)⁻¹ * (Real.sqrt K * r ^ (-1 / 4 : ℝ) *
        Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hg k (cubeDomain Q) nu reverse) Z Z x) +
        K * r ^ (1 / 2 : ℝ) * Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)) := by
  intro r Z
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 := zero_lt_one.trans_le hd
  have hd2 : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hd0
  have hK0 : 0 ≤ K := hd2.le.trans hK
  have hK' : 1 ≤ K / (d : ℝ) ^ 2 := (le_div_iff₀ hd2).2 (by simpa only [one_mul])
  have H (l : ℕ) (R : Homogenization.TriadicCube d) (hR : R ∈ descendantsAtDepth Q l) :
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain R)
        (anchoredCellCoeff hg k (cubeDomain R) nu reverse))‖ ≤
        K / (d : ℝ) ^ 2 * cubeScaleFactor R ^ (-1 / 2 : ℝ) := by
    rw [← mul_div_right_comm]
    exact (le_div_iff₀ hd2).2 ((mul_comm _ _).trans_le (hmat l R hR))
  have hs := sqrt_integral_cellprob_pair_projection_le hg k Q nu reverse hK' H v j n
    (descendantsAtDepth Q n) (fun _ hx => hx)
  have hpart : (⋃ R ∈ descendantsAtDepth Q n, openCubeSet R) =ᵐ[volume] openCubeSet Q :=
    (ae_eq_openCubeSet_iUnion_cellpair_descendants Q n).symm
  dsimp only at hs
  simp_rw [setIntegral_congr_set hpart] at hs
  refine hs.trans ?_
  let E := Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
    (anchoredCellCoeff hg k (cubeDomain Q) nu reverse) Z Z x)
  let G := Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)
  change Real.sqrt (K / (d : ℝ) ^ 2) * r ^ (-1 / 4 : ℝ) * E +
    (Real.sqrt (d : ℝ) * (K / (d : ℝ) ^ 2) * r ^ (1 / 2 : ℝ)) * G ≤
    (d : ℝ)⁻¹ * (Real.sqrt K * r ^ (-1 / 4 : ℝ) * E + K * r ^ (1 / 2 : ℝ) * G)
  rw [Real.sqrt_div hK0, Real.sqrt_sq hd0.le, mul_add]
  have hsD : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.2 (Or.inr hd)
  have hcoef : Real.sqrt (d : ℝ) * (K / (d : ℝ) ^ 2) ≤ (d : ℝ)⁻¹ * K := by
    calc
      _ ≤ (d : ℝ) * (K / (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsD (div_nonneg hK0 hd2.le)
      _ = _ := by field_simp
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by dsimp [r, cubeScaleFactor]; positivity) _))
    (Real.sqrt_nonneg _)

end SpontaneousStochasticity.Cellprob
