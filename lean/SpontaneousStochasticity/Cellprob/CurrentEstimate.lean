module

public import SpontaneousStochasticity.Cellprob.IntervalBounds
public import SpontaneousStochasticity.Cellprob.TestPair
public import SpontaneousStochasticity.Frozen.Defs.CurrentEnergy
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Cellprob.ProjectionAverage
import SpontaneousStochasticity.Cellprob.TestTelescope
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Gauge.Covariance
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import Homogenization.Sobolev.Foundations.DifferenceQuotient

/-! # The deterministic local current estimate on a finite dyadic interval -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open Cellpair Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

private theorem currentEnergy_toReal_eq_signed {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) (reverse : Bool)
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))) :
    let k' := if reverse then Gauge.negateOmegaReg k else k
    let X : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    (currentEnergy hg k' nu v j).toReal =
      ∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
        (anchoredCellCoeff hg k (cubeDomain Q) nu reverse) X X x := by
  intro k' X
  let U := cubeDomain Q
  let a := anchoredCellCoeff hg k U nu reverse
  let f := doubledBlockPairingIntegrand U a X X
  have ha (x : Vec d) : (anchoredCellCoeff hg k' U nu false).toCoeffField x =
      a.toCoeffField x := by
    simp only [a, anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    cases reverse
    · rfl
    · exact congrArg (nu.1 • (1 : Mat d) + ·) (Gauge.anchoredStream_negate_omegaReg hg k x)
  have he : currentEnergy hg k' nu v j =
      ∫⁻ x in openCubeSet Q, ENNReal.ofReal (f x) := by
    refine (currentEnergy_eq_cellpair_lintegral hg k' U nu v j).trans ?_
    apply lintegral_congr
    intro x
    change ENNReal.ofReal
      (blockVecDot (X.eval x)
        (blockMatVecMul (blockMatrixOfCoeff ((anchoredCellCoeff hg k' U nu false).toCoeffField x))
          (X.eval x))) = ENNReal.ofReal (f x)
    rw [ha]
    rfl
  have hJ : MemVectorL2 (openCubeSet Q) X.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp j.1.1)
  have hi : IntegrableOn f (openCubeSet Q) volume :=
    integrableOn_doubledBlockPairingIntegrand a v.grad_memVectorL2 hJ v.grad_memVectorL2 hJ
  have hn : 0 ≤ᵐ[volume.restrict (openCubeSet Q)] f :=
    a.aeElliptic.mono fun x hx => blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x)
  rw [he, integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]

/-- Every finite dyadic factor dominates the square of the dimension. -/
theorem cellprob_sq_dimension_le_dyadicFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (i : ℕ) (hfin : cellDyadicFactor hg k Q i ≠ ⊤) :
    (d : ℝ) ^ 2 ≤ (cellDyadicFactor hg k Q i).toReal := by
  have hm : (d : ℝ≥0∞) ^ 2 ≤ cellDyadicFactor hg k Q i := by
    rw [cellDyadicFactor]
    calc
      _ ≤ 2 * (d : ℝ≥0∞) ^ 2 := by
        simpa only [one_mul] using mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          ((d : ℝ≥0∞) ^ 2)
      _ ≤ _ := by
        conv_lhs => rw [← mul_one (2 * (d : ℝ≥0∞) ^ 2)]
        exact mul_le_mul_right ((le_sup_left : (1 : ℝ≥0∞) ≤
          cellCostFactor hg k Q (cellDyadicViscosity i) (gamma / 4)).trans le_add_self) _
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_natCast] using ENNReal.toReal_mono hfin hm

/-- The local current estimate for either sign on a finite dyadic interval.
The dimension cost, the two distinct powers of the side length, and the
unnormalized norms are exactly those of the source. -/
theorem cellprob_localCurrentEstimate_dyadic {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (i : ℕ) (hfin : cellDyadicFactor hg k Q i ≠ ⊤)
    (nu : {v : ℝ // 0 < v}) (hl : (cellDyadicViscosity i).1 / 2 ≤ nu.1)
    (hu : nu.1 ≤ (cellDyadicViscosity i).1) (reverse : Bool)
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
    (n : ℕ) (V W : Fin d → H1Function (openCubeSet Q)) :
    let F (x : Vec d) (i : Fin d) := (V i).toFun x
    let G (x : Vec d) (i : Fin d) := (W i).toFun x
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    let K := (cellDyadicFactor hg k Q i).toReal
    let k' := if reverse then Gauge.negateOmegaReg k else k
    |(∫ x in openCubeSet Q, vecDot (v.grad x) (F x)) +
        ∫ x in openCubeSet Q, vecDot (fun i => j.1.1 x i) (G x)| ≤
      (Real.sqrt K * r ^ (-1 / 4 : ℝ) * Real.sqrt (currentEnergy hg k' nu v j).toReal +
        K * r ^ (1 / 2 : ℝ) * ‖j.1.2‖) *
          (currentPairL2Norm (openCubeSet Q) F G + r * Real.sqrt (currentTestGradientSq V W)) := by
  intro F G r K k'
  let X : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let a := anchoredCellCoeff hg k (cubeDomain Q) nu reverse
  let E := Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q) a X X x)
  let D := Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)
  have hK := cellprob_sq_dimension_le_dyadicFactor hg k Q i hfin
  have hK0 : 0 ≤ K := (sq_nonneg _).trans hK
  have hproj := cellprob_currentProjection_le hg k Q nu reverse hK
    (fun l R hR => (cellBounds_of_finite_dyadicFactor hg k Q i hfin nu hl hu ⟨l, R, hR⟩ reverse).1)
    v j
  have hflux : MemVectorL2 (openCubeSet Q) X.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp j.1.1)
  have hnorm : ‖j.1.2‖ = D := by
    unfold D
    rw [← Real.sqrt_sq (norm_nonneg j.1.2), Lp.norm_def]
    congr 1
    exact toReal_eLpNorm_two_sq_eq_integral_sq (Lp.memLp j.1.2)
  rw [currentEnergy_toReal_eq_signed hg k Q nu reverse v j, hnorm]
  have hcoef (r : ℝ) : currentScaleFactor (Real.sqrt K * E) (K * D) r =
      Real.sqrt K * r ^ (-1 / 4 : ℝ) * E + K * r ^ (1 / 2 : ℝ) * D := by
    unfold currentScaleFactor
    ring
  have hbound := abs_integral_cellprob_current_pair_le_of_projection Q v.grad_memVectorL2 hflux V W
    (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg _)) (mul_nonneg hK0 (Real.sqrt_nonneg _))
    (fun l => by rw [hcoef]; exact hproj l) n
  change _ ≤ currentScaleFactor (Real.sqrt K * E) (K * D) r *
    (currentPairL2Norm (openCubeSet Q) F G + r * Real.sqrt (currentTestGradientSq V W)) at hbound
  rwa [hcoef] at hbound

end SpontaneousStochasticity.Cellprob
