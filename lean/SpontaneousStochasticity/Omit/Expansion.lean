module

public import SpontaneousStochasticity.Interfaces.Perturb
public import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence
import SpontaneousStochasticity.Perturb.SkewDivergence
import Homogenization.Sobolev.H1.Algebra.H1Function
import Homogenization.Sobolev.PotentialSolenoidalL2Realization
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The deterministic expansion and the two orders of the pairing -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Homogenization Homogenization.PotentialSolenoidalL2Data Interfaces.Perturb MeasureTheory
open scoped ENNReal

private theorem omission_sub_weak {d : ℕ} {U : Set (Vec d)} {A : CoeffField d}
    {lam upper : ℝ} (hA : IsEllipticFieldOn lam upper U A)
    {u v : H1Function U} {F G : Vec d → Vec d}
    (hu : IsDivFormWeakSolutionOn A U u F) (hv : IsDivFormWeakSolutionOn A U v G)
    (hF : MemVectorL2 U F) (hG : MemVectorL2 U G) :
    IsDivFormWeakSolutionOn A U (u - v) (fun x => F x - G x) := by
  intro φ
  have hflux (w : H1Function U) :
      MemVectorL2 U (fun x => matVecMul (A x) (w.grad x)) :=
    memVectorL2_matVecMul_of_isEllipticFieldOn hA w.grad_memVectorL2
  have hsplit (x : Vec d) : matVecMul (A x) ((u - v).grad x) =
      matVecMul (A x) (u.grad x) - matVecMul (A x) (v.grad x) := by
    rw [H1Function.sub_grad]
    simp only [sub_eq_add_neg, matVecMul_add, matVecMul_neg]
  rw [integral_vecDot_sub_split (hflux u) (hflux v) hsplit φ,
    integral_vecDot_sub_split hF hG (fun _ => rfl) φ, hu φ, hv φ]
  ring

private theorem omission_affine_isHarmonic {d : ℕ} {U : Set (Vec d)}
    {A : CoeffField d} {lam upper : ℝ} (hA : IsEllipticFieldOn lam upper U A)
    (p : Vec d) (u : Fin d → H1Function U)
    (hu : ∀ i, IsDivFormWeakSolutionOn A U (u i) 0) :
    IsDivFormWeakSolutionOn A U (∑ i, p i • u i) 0 := by
  classical
  have hflux (w : H1Function U) :
      MemVectorL2 U (fun x => matVecMul (A x) (w.grad x)) :=
    memVectorL2_matVecMul_of_isEllipticFieldOn hA w.grad_memVectorL2
  suffices ∀ s : Finset (Fin d), IsDivFormWeakSolutionOn A U (∑ i ∈ s, p i • u i) 0 from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => intro φ; simp [H1Function.zero_grad, matVecMul_zero, vecDot_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro φ
    have hsplit (x : Vec d) :
        matVecMul (A x) ((p i • u i + ∑ j ∈ s, p j • u j).grad x) =
          matVecMul (A x) ((p i • u i).grad x) +
            matVecMul (A x) ((∑ j ∈ s, p j • u j : H1Function U).grad x) := by
      simp only [H1Function.add_grad, matVecMul_add]
    rw [integral_vecDot_add_split (hflux _) (hflux _) hsplit φ, ih φ]
    simp only [H1Function.smul_grad, matVecMul_smul]
    rw [integral_vecDot_smul_split, hu i φ]
    simp [vecDot_zero_left]

private theorem omission_load_memVectorL2 {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (B : Fin d → Fin d → W1pFunction U ∞)
    (u : H1Function U) (c : ℝ) :
    MemVectorL2 U (fun x => (u x - c) • weakSkewColumnDivergence B x) := by
  refine memLp_pi_iff.mpr fun j => ?_
  have hD : MemLpOn U ∞ (fun x => weakSkewColumnDivergence B x j) :=
    memLp_finsetSum Finset.univ (fun i _ => (B i j).gradMemLp i)
  have hU : MemLpOn U 2 (fun x => u x - c) := u.memL2.sub (memLp_const c)
  exact hU.fun_mul hD

/-- The spatial decomposition in `sections/05-contraction.tex:235–239`,
with the load formed from the skew entries and the mean of the potential
on the expansion cube. The same theorem applies to the transposed
coefficient with its own entries and its own averaged slope. -/
theorem omission_two_scale_expansion
    {d : ℕ} [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hne : U.Nonempty)
    {A : CoeffField d} {lam upper : ℝ} (hA : IsEllipticFieldOn lam upper U A)
    (hA_bound : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (B : Fin d → Fin d → W1pFunction U ∞)
    (hB : ∀ᵐ x ∂volume.restrict U, (Matrix.of (fun i j => B i j x)).transpose =
      -Matrix.of (fun i j => B i j x))
    (u : H1Function U) (p : Vec d) (ui : Fin d → H1Function U)
    (hu : IsDivFormWeakSolutionOn (fun x => A x + Matrix.of (fun i j => B i j x)) U u 0)
    (hui : ∀ i, IsDivFormWeakSolutionOn A U (ui i) 0) :
    let F := fun x => (u x - volumeAverage U u.toFun) • weakSkewColumnDivergence B x
    let uAff := ∑ i, p i • ui i
    MemVectorL2 U F ∧ IsDivFormWeakSolutionOn A U uAff 0 ∧ IsDivFormWeakSolutionOn A U u F ∧
      ∃ (w : H10Function U) (η : H1Function U),
        IsDivFormWeakSolutionOn A U w.toH1Function F ∧
        IsDivFormWeakSolutionOn A U η 0 ∧
        IsDivFormWeakSolutionOn A U (η + w.toH1Function) F ∧
        u = uAff + w.toH1Function + η := by
  intro F uAff
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hF : MemVectorL2 U F := omission_load_memVectorL2 B u (volumeAverage U u.toFun)
  have haff : IsDivFormWeakSolutionOn A U uAff 0 := omission_affine_isHarmonic hA p ui hui
  have hzero : MemVectorL2 U (0 : Vec d → Vec d) := MemLp.zero
  have huF : IsDivFormWeakSolutionOn A U u F := by
    have hmove := Perturb.perturb_skew_divergence hU.isOpen hU.isBoundedDomain.isBounded
      B hB (volumeAverage U u.toFun) u A 0 hA_bound hzero
    have hload : F = fun x => (u x - volumeAverage U u.toFun) •
        (fun j => ∑ i, (B i j).grad x i) := rfl
    rw [hload]
    simpa only [Pi.zero_apply, zero_add] using hmove.mp hu
  obtain ⟨w, hw⟩ :=
    exists_isZeroTraceDirichletRhsWeakSolution_of_potentialZeroTraceClosureRealization
      (g := fun x => -F x) hF.neg
      (hasPotentialZeroTraceClosureRealization_of_isOpenBoundedConvexDomain hU) hne hA
  have hwF : IsDivFormWeakSolutionOn A U w.toH1Function F := by
    intro φ
    rw [← integral_vecDot_neg_split F φ]
    exact hw φ
  let η := u - uAff - w.toH1Function
  have hrem : IsDivFormWeakSolutionOn A U (u - uAff) F := by
    simpa only [Pi.zero_apply, sub_zero] using omission_sub_weak hA huF haff hF hzero
  have heta : IsDivFormWeakSolutionOn A U η 0 := by
    simpa only [sub_self, ← Pi.zero_def] using omission_sub_weak hA hrem hwF hF hF
  have heq : η + w.toH1Function = u - uAff := sub_add_cancel _ _
  refine ⟨hF, haff, huF, w, η, hwF, heta, heq ▸ hrem, ?_⟩
  dsimp only [η]
  abel

/-- The pointwise pairing expansion inside the stationary integral of
`sections/05-contraction.tex:241`. The two remainder terms use different
orders: the forward remainder against the adjoint affine term, and the
full forward term against the adjoint remainder. -/
theorem omission_pairing_expansion {d : ℕ}
    (g gAff gRem gstar gstarAff gstarRem : Vec d)
    (hg : g = gAff + gRem) (hgstar : gstar = gstarAff + gstarRem) :
    vecDot g gstar = vecDot gAff gstarAff + vecDot gRem gstarAff + vecDot g gstarRem := by
  rw [hgstar, vecDot_add_right, hg, vecDot_add_left]

end SpontaneousStochasticity.Omit
