module

public import SpontaneousStochasticity.Omit.Expansion
public import SpontaneousStochasticity.Interfaces.Blocksetup
import Homogenization.Sobolev.W1p.BasicLemmas
import Algsuperdiff.Section3.Provider.Corrector.SolenoidalStream

/-! # The expansion with the classical upper-shell load -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Interfaces.Blocksetup Interfaces.Perturb
open Algsuperdiff.Section4.Support Algsuperdiff.Section3.Provider.Corrector
open scoped ENNReal Matrix.Norms.Elementwise

/-- On the physical expansion cube the weak skew divergence agrees with
the classical column divergence. The forced part uses the zero-trace
sign convention of ABK (2.79) and (2.82). -/
theorem omission_classical_two_scale_expansion {d : ℕ} [NeZero d] {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hne : Q.Nonempty)
    {A : CoeffField d} {lam upper : ℝ} (hA : IsEllipticFieldOn lam upper Q A)
    (hAc : Continuous A) (H : Vec d → Mat d) (hH : ContDiff ℝ 2 H)
    (hskew : ∀ x, (H x).transpose = -H x)
    (u : H1Function Q) (p : Vec d) (ui : Fin d → H1Function Q)
    (hu : IsDivFormWeakSolutionOn (fun x => A x + H x) Q u 0)
    (hui : ∀ i, IsDivFormWeakSolutionOn A Q (ui i) 0) :
    let F := fun x => (u.toFun x - volumeAverage Q u.toFun) • blockColumnDivergence H x
    let uAff := ∑ i, p i • ui i
    MemVectorL2 Q F ∧ IsDivFormWeakSolutionOn A Q uAff 0 ∧ IsDivFormWeakSolutionOn A Q u F ∧
      ∃ (w : H10Function Q) (η : H1Function Q),
        IsZeroTraceDirichletRhsWeakSolution A Q w (-F) ∧
        IsDivFormWeakSolutionOn A Q η 0 ∧
        IsDivFormWeakSolutionOn A Q (η + w.toH1Function) F ∧
        u = uAff + w.toH1Function + η := by
  intro F uAff
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hb (i j : Fin d) : MemLpOn Q ∞ (fun x => A x i j) := by
    have Hc : Continuous (fun x => A x i j) := (continuous_apply j).comp ((continuous_apply i).comp hAc)
    obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn Hc.continuousOn
    exact MemLp.of_bound Hc.aestronglyMeasurable B
      (ae_restrict_of_forall_mem hQ.isOpen.measurableSet fun x hx => hB x (subset_closure hx))
  have hentry (i j : Fin d) : ContDiff ℝ 1 (fun x => H x i j) := by
    exact ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin d → ℝ) i).comp hH)).of_le (by norm_num)
  let B (i j : Fin d) : W1pFunction Q ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hQ (hentry i j)
  have heq (x : Vec d) : Matrix.of (fun i j => B i j x) = H x := rfl
  have hs : ∀ᵐ x ∂volume.restrict Q, (Matrix.of (fun i j => B i j x)).transpose =
      -Matrix.of (fun i j => B i j x) := ae_of_all _ fun x => by rw [heq, hskew]
  have hw : IsDivFormWeakSolutionOn (fun x => A x + Matrix.of (fun i j => B i j x)) Q u 0 := by
    simpa only [heq] using hu
  obtain ⟨hF, hAff, huF, w, η, hwF, hη, hηw, huEq⟩ :=
    omission_two_scale_expansion hQ hne hA hb B hs u p ui hw hui
  have hdiv : weakSkewColumnDivergence B = blockColumnDivergence H := rfl
  rw [hdiv] at hF huF hwF hηw
  refine ⟨hF, hAff, huF, w, η, ?_, hη, hηw, huEq⟩
  intro φ
  have h := hwF φ
  simp only [Pi.neg_apply, vecDot_neg_left, integral_neg] at h ⊢
  exact h

end SpontaneousStochasticity.Omit
