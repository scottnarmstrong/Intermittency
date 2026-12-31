module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Cellpair.HolderTest
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Cellprob.CurrentEstimate
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.W1p.ZeroExtensionGraph
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # Gradient pairing bounds on the centered cube -/

public section

namespace SpontaneousStochasticity.Current

open Cellpair Cellprob Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent TopologicalSpace
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

private theorem current_energy_readout {d : ℕ} {gamma : ℝ} {Q : Homogenization.TriadicCube d}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (reverse : Bool)
    (v : H1Function (openCubeSet Q))
    (J : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))) :
    let sample := if reverse then killedNegateSample j else j
    let field : DoubledField d := ⟨v.grad, fun x i => J.1.1 x i⟩
    (currentEnergy hg sample nu v J).toReal =
      ∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
        (anchoredCellCoeff hg j (cubeDomain Q) nu reverse) field field x := by
  intro sample X
  let U := cubeDomain Q
  let a := anchoredCellCoeff hg j U nu reverse
  let f := doubledBlockPairingIntegrand U a X X
  have ha (x : Vec d) : (anchoredCellCoeff hg sample U nu false).toCoeffField x =
      a.toCoeffField x := by
    simp only [a, anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    cases reverse
    · rfl
    · exact congrArg (nu.1 • (1 : Mat d) + ·) (killed_anchoredStream_negate hg j x)
  have he : currentEnergy hg sample nu v J = ∫⁻ x in openCubeSet Q, ENNReal.ofReal (f x) := by
    refine (currentEnergy_eq_cellpair_lintegral hg sample U nu v J).trans ?_
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (blockVecDot (X.eval x)
      (blockMatVecMul (blockMatrixOfCoeff ((anchoredCellCoeff hg sample U nu false).toCoeffField x))
        (X.eval x))) = ENNReal.ofReal (f x)
    rw [ha]
    rfl
  have hJ : MemVectorL2 (openCubeSet Q) X.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp J.1.1)
  have hi : IntegrableOn f (openCubeSet Q) volume :=
    integrableOn_doubledBlockPairingIntegrand a v.grad_memVectorL2 hJ v.grad_memVectorL2 hJ
  have hn : 0 ≤ᵐ[volume.restrict (openCubeSet Q)] f :=
    a.aeElliptic.mono fun x hx => blockMatrixOfCoeff_quadratic_nonneg hx (X.eval x)
  rw [he, integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]

/-- On a dyadic viscosity interval, the finite signed cell factors control
the gradient pairing in the Hölder norm on the centered cube. -/
theorem current_exists_gradient_pairing_bound {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (M : ℕ+) {beta : ℝ}
    (hbeta : 5 * gamma / 8 < beta) (hbeta1 : beta ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (j : OmegaReg d gamma) (reverse : Bool) (i : ℕ)
        (_ : cellDyadicFactor hg j (originCube d M.val) i < ⊤)
        (nu : {r : ℝ // 0 < r}) (_ : (cellDyadicViscosity i).1 / 2 ≤ nu.1)
        (_ : nu.1 ≤ (cellDyadicViscosity i).1)
        (trial : DirichletTrial (SpontaneousStochasticity.triadicCube d M)),
        let U : Set (Vec d) := SpontaneousStochasticity.triadicCube d M
        let sample := if reverse then killedNegateSample j else j
        let K := (cellDyadicFactor hg j (originCube d M.val) i).toReal
        ∀ (G : Vec d → Vec d), ContinuousOn G (closure U) →
          ∀ A H : ℝ, 0 ≤ A → 0 ≤ H →
          (∀ x ∈ U, ‖HilbertVec.ofVec (G x)‖ ≤ A) →
          (∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (G x - G y)‖ ≤
            H * ‖HilbertVec.ofVec (x - y)‖ ^ beta) →
          |∫ x in U, vecDot (trial.1.toH1Function.grad x) (G x)| ≤
            B * (Real.sqrt K * Real.sqrt (currentEnergy hg sample nu
              trial.1.toH1Function trial.2).toReal + K * ‖trial.2.1.2‖) * (A + H) := by
  let Q := originCube d M.val
  let U : Opens (Vec d) := ⟨openCubeSet Q, isOpen_openCubeSet Q⟩
  have he : SpontaneousStochasticity.triadicCube d M = U :=
    Opens.ext (triadicCube_eq_cellpair_openCubeSet d M)
  obtain ⟨B, hB, hbound⟩ := exists_abs_integral_cellpair_gradient_holder_le Q
    (a := 5 * gamma / 4) (β := beta)
    (by linarith only [hg.1]) (by linarith only [hg.2]) (by linarith only [hbeta]) hbeta1
  refine ⟨B, hB, fun j reverse i hfin nu hlo hhi => ?_⟩
  rw [he]
  intro trial U' sample K G hcont A H hA hH hsup hosc
  have hK : 1 ≤ K := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    exact (one_le_pow₀ hd).trans (cellprob_sq_dimension_le_dyadicFactor hg j Q i hfin.ne)
  have hcost (n : ℕ) (R : Homogenization.TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) :=
    (cellBounds_of_finite_dyadicFactor hg j Q i hfin.ne nu hlo hhi ⟨n, R, hR⟩ reverse).2
  have h := hbound hg j nu reverse hK hcost trial.1.toH1Function trial.2
    G hcont A H hA hH hsup hosc
  dsimp only at h
  have henergy := current_energy_readout (Q := Q) hg j nu reverse trial.1.toH1Function trial.2
  dsimp only at henergy
  rw [← henergy] at h
  have hsource : Real.sqrt (∫ x in openCubeSet Q, (trial.2.1.2 x) ^ 2) = ‖trial.2.1.2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg trial.2.1.2), ← real_inner_self_eq_norm_sq]
    congr 1
    symm
    exact (L2.inner_def trial.2.1.2 trial.2.1.2).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => (Real.inner_apply _ _).trans (sq _).symm))
  rwa [hsource] at h

/-- The zero trace permits integration by parts against smooth tests
whose support meets the boundary of the cube. -/
theorem current_pair_weak_derivative {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (v : H10Function U) (i : Fin d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (∫ x in U, v.toH1Function.grad x i * f x) =
      -(∫ x in U, v.toH1Function.toFun x * fderiv ℝ f x (basisVec i)) := by
  have h := v.hasWeakGradientOn_univ_zeroExtension hU i f hf hs (Set.subset_univ _)
  rw [Measure.restrict_univ] at h
  have hv : (fun x => v.zeroExtension x * fderiv ℝ f x (basisVec i)) =
      U.indicator (fun x => v.toH1Function.toFun x * fderiv ℝ f x (basisVec i)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have hg : (fun x => v.zeroExtensionGrad x i * f x) =
      U.indicator (fun x => v.toH1Function.grad x i * f x) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hv, hg, integral_indicator hU, integral_indicator hU] at h
  rw [h, neg_neg]

end SpontaneousStochasticity.Current
