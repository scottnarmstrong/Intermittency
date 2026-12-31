module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # The named path properties on the current event -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Filter Homogenization MeasureTheory MarkovProcess Resolvent
open Algsuperdiff.Frozen.Assumptions
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect
open Interfaces.Occupation Interfaces.Oplimit Interfaces.Scalar Interfaces.Tight
open scoped ENNReal NNReal Topology

/-- On the overlap with a supplied inviscid locus, both signs have
moving-start convergence, killed occupation identification and the
viscous and inviscid dissipation identities. Conditional on `p.selection`, `p.occupation.modulus`(i)
and `p.dissipation`. -/
theorem oplimit_current_event_path_clauses_cond
    (h_selection : selectionPropStmt) (h_occupation : occupationModulusIStmt)
    (h_diss : dissipationStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    {cells : ℕ+ → Set (ShellSequence d)} {Acc Aop Astar Adiss : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hg P Acc) (hStarAcc : Astar ⊆ Acc)
    (hStarSign : SignInvariant Astar) (hStarReg : Astar ⊆ OmegaReg d gamma)
    (Lstar : Astar → Vec d → PathLaw d) (hStar : selectedOnEvent hd hg hStarReg Lstar)
    (hReady : ∀ j : Astar,
      killedResolventsConverge hd hg ⟨j.1, hStarReg j.2⟩ ∧
        viscousTightFromCompacts hd hg ⟨j.1, hStarReg j.2⟩)
    (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
    (j : A) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (rev : Bool) :
    let jA : A := if rev then ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩ else j
    let s : OmegaReg d gamma := ⟨jA.1, hAreg jA.2⟩
    let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
    selectedFromMovingStarts hd hg s (L jA) ∧
    (∀ (x : Vec d) (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
      ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
        (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
        ∃! u, isZeroKilledResolvent hd hg s 0 (pow_pos zero_lt_three M.val)
            ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u ∧
          u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
            ∂(L jA x).toMeasure) ∧
    (∀ (f : L2) (T : ℝ≥0), 0 < T →
      ∀ nu : {v : ℝ // 0 < v},
        ∃ theta D, IsL2PathOrbit (viscous s nu) ⊤ f theta ∧
          isViscousScalarOn hg s nu T f theta D ∧
          (∀ theta' D', isViscousScalarOn hg s nu T f theta' D' →
            Set.EqOn theta' theta (Set.Icc 0 T)) ∧
          ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖D t‖ ^ 2)) ∧
    ∀ (f : L2) (T : ℝ≥0), 0 < T →
      ∀ thetaStar : ℝ≥0 → L2, IsL2PathOrbit (L jA) ⊤ f thetaStar →
        (∀ thetaNu : {v : ℝ // 0 < v} → ℝ≥0 → L2,
          (∀ nu, IsL2PathOrbit (viscous s nu) ⊤ f (thetaNu nu)) →
          Tendsto (fun nu => thetaNu nu T) (comap Subtype.val (𝓝[Set.Ioi 0] 0))
            (𝓝 (thetaStar T))) ∧
        ∀ g : Vec d → ℝ, Measurable g → (∀ᵐ x ∂volume, g x = f x) →
          let sample := fun w : ContinuousPath (Vec d) => g (w T)
          let variance := fun x : Vec d =>
            (∫ w, (sample w) ^ 2 ∂(L jA x).toMeasure) -
              (∫ w, sample w ∂(L jA x).toMeasure) ^ 2
          (∀ᵐ x ∂volume, Integrable (fun w => (sample w) ^ 2) (L jA x).toMeasure) ∧
          Integrable variance volume ∧ ‖f‖ ^ 2 - ‖thetaStar T‖ ^ 2 = ∫ x, variance x := by
  intro jA s L2
  have hjstar : j.1 ∈ Astar := hj.1.2
  have hjAstar : jA.1 ∈ Astar := by
    cases rev
    · exact hjstar
    · exact (hStarSign j.1).2 hjstar
  let jstar : Astar := ⟨jA.1, hjAstar⟩
  have hFixed : isSelectedPathLaw hd hg s (Lstar jstar) := hStar jstar
  have hEq : L jA = Lstar jstar :=
    LimitSelection.isInviscidLimitFamily_eq_selectedPathLaw hd hg hvis hL jA hFixed
  have hvisEq (k : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) :
      viscous k nu = Viscous.livePathLawFor hd hg k nu :=
    Viscous.isViscousPathFamily_unique hd (hvis k nu)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg k nu)
  have he : viscous = Viscous.livePathLawFor hd hg := funext fun k => funext (hvisEq k)
  have hCanonical : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L := he ▸ hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨Q, hQ, hMoving⟩ := h_selection.1 hd hg s (hReady jstar).1 (hReady jstar).2
    have hQL : L jA = Q :=
      LimitSelection.isInviscidLimitFamily_eq_selectedPathLaw hd hg hvis hL jA hQ
    exact hQL.symm ▸ hMoving
  · intro x M hx lam hlam f hf
    have h := h_occupation d hd gamma hg P Acc Astar hStarReg Lstar hStar hAcc hStarAcc
      jstar x M hx lam hlam f hf
    simpa only [hEq] using h
  · intro f T hT nu
    simpa only [he] using h_diss.1 d hd gamma hg s f T hT nu
  · intro f T hT thetaStar hthetaStar
    have h := h_diss.2 d hd gamma hg P A hAreg L hCanonical jA f T hT thetaStar hthetaStar
    simpa only [he] using h

end SpontaneousStochasticity.CurrentOperatorLimit
