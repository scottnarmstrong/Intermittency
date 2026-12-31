module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.SignedCutoff
import SpontaneousStochasticity.Dirmean.MeasurablePotential
import SpontaneousStochasticity.Dirmean.CorrectorEnergy
import SpontaneousStochasticity.Resolvent.Killed.Resolvent

/-! # Signed coefficient and gradient data for the mean pairing -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Interfaces.Dirmean Interfaces.Fixed
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)

/-- The retained cutoff and its negative are fixed-cutoff fields on the
same restriction sigma algebra. -/
theorem dirichlet_pure_cutoff_data {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) :
    let κ := fun (ω : ShellSequence d) x => Blocks.retainedShellSum m ∅ ∅ ω x
    let A := fun ω x => ν.1 • (1 : Mat d) + κ ω x
    let At := fun ω x => (A ω x).transpose
    let G : {M : MeasurableSpace (ShellSequence d) // M ≤ MeasurableSpace.pi} :=
      ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel (d := d) (Set.Iic m)⟩
    isFixedCutoffField γ m m κ G ∧ isFixedCutoffField γ m m (fun ω x => -κ ω x) G ∧
      Measurable (Function.uncurry A) ∧ Measurable (Function.uncurry At) ∧
      At = fun ω x => ν.1 • (1 : Mat d) + -κ ω x := by
  intro κ A At G
  obtain ⟨hF, _, hm, _, _⟩ := dirichlet_signed_cutoff hP ν m false
  obtain ⟨hFt, he, hmt, _, _⟩ := dirichlet_signed_cutoff hP ν m true
  refine ⟨?_, ?_, hm, hmt, ?_⟩
  · simpa only [Bool.false_eq_true, ite_false, one_smul] using hF
  · simpa only [ite_true, neg_one_smul] using hFt
  · funext ω x
    change ((ν.1 • (1 : Mat d) + κ ω x).transpose) = _
    simpa only [Interfaces.Compare.comparisonOrient, ite_true, neg_one_smul] using he ω x

/-- A Dirichlet solution and a stationary solution with the same slope
have a harmonic difference whose gradient class is measurable. -/
theorem dirichlet_difference_data {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : Set.Ioi (0 : ℝ)) (n : ℤ)
    (e : Vec d) (he : vecNormSq e = 1) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let A := fun ω x => ν.1 • (1 : Mat d) + κ ω x
    ∀ w u : ShellSequence d → H1Function Q, Measurable (Function.uncurry A) →
      (∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (A ω) e (w ω) ∧
        IsDivFormWeakSolutionOn (A ω) Q (u ω) 0) →
      ∀ X : ShellSequence d → HilbertVectorL2 Q,
        (∀ᵐ ω ∂P.toMeasure,
          (X ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (u ω).grad) →
        ∃ W : ShellSequence d → HilbertVectorL2 Q, Measurable W ∧
          (∀ᵐ ω ∂P.toMeasure,
            (W ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (w ω).grad) ∧
          (∀ᵐ ω ∂P.toMeasure,
            ((W ω - X ω : HilbertVectorL2 Q) : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q]
              hilbertifyVecField (w ω - u ω).grad) ∧
          ∀ᵐ ω ∂P.toMeasure, IsDivFormWeakSolutionOn (A ω) Q (w ω - u ω) 0 := by
  intro Q A w u hA hsol X hXu
  have he' : ‖HilbertVec.ofVec e‖ ^ 2 = 1 := by rw [HilbertVec.norm_sq_eq_vecDot]; exact he
  have he₁ := (sq_eq_sq₀ (norm_nonneg (HilbertVec.ofVec e)) zero_le_one).mp (he'.trans (one_pow _).symm)
  have heA (ω : ShellSequence d) : ∃ L, IsEllipticFieldOn ν L Q (A ω) :=
    Resolvent.killed_exists_viscous_ellipticity (Resolvent.killed_openCube_domain 0 _)
      ν.2 (hκ.2.2.1 ω) (hκ.2.1 ω).continuousOn
  obtain ⟨_, W, _, hW, hWw⟩ := exists_dirichlet_measurable_classes n ν e he₁ A hA heA
  have hw : ∀ᵐ ω ∂P.toMeasure,
      (W ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (w ω).grad :=
    hsol.mono fun ω hω => (hWw ω (w ω) hω.1).2.symm
  refine ⟨W, hW, hw, ?_, ?_⟩
  · filter_upwards [hw, hXu] with ω hh hXω
    filter_upwards [Lp.coeFn_sub (W ω) (X ω), hh, hXω] with x hx hwx hux
    rw [hx, Pi.sub_apply, hwx, hux, H1Function.sub_grad]
    exact ((HilbertVec.continuousLinearEquivVec d).symm.map_sub _ _).symm
  · filter_upwards [hsol] with ω ⟨hw, hu⟩
    obtain ⟨L, hL⟩ := heA ω
    exact dirichlet_difference_harmonic hL hw.2 hu

end SpontaneousStochasticity.Dirmean
