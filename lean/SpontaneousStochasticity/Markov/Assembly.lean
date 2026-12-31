module

public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Credit.TrimSelection
import SpontaneousStochasticity.Markov.CompactTests
import SpontaneousStochasticity.Markov.CompactError
import SpontaneousStochasticity.Markov.Duality
import SpontaneousStochasticity.Markov.Feller

/-! # The Markov statements on a common event, with the selection hypotheses proved -/

public section

namespace SpontaneousStochasticity.Markov

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped BoundedContinuousFunction NNReal Topology

/-- Initial position, start continuity and compact-uniform Lévy–Prokhorov convergence. -/
theorem selectionCompactUniformStmt_holds : selectionCompactUniformStmt :=
  selectionCompactUniformStmt_cond LimitSelection.selectionLemmaStmt_holds

/-- Locally uniform convergence of the expectations of bounded continuous path tests. -/
theorem limitUniformPathTest_on_selection
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (cc : Set (ShellSequence d)) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Interfaces.Closed.isClosedCubeEvent hd hg P cc →
    ∀ c : ℝ, 0 < c → ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ (k : {m : ℤ // m ≠ 0} → ℕ) (j : OmegaReg d gamma),
      j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
      ∀ neg : Bool, let sample := if neg then Gauge.negateOmegaReg j else j
      ∀ L, isSelectedPathLaw hd hg sample L →
        ∀ (F : ContinuousPath (Vec d) →ᵇ ℝ) (K : Set (Vec d)), IsCompact K →
        ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
          ∀ nu : Ioi (0 : ℝ), nu.1 < delta → ∀ x ∈ K,
            |(∫ w, F w ∂(Viscous.livePathLawFor hd hg sample nu x).toMeasure) -
              ∫ w, F w ∂(L x).toMeasure| < eps :=
  limitUniformPathTest_on_selection_cond LimitSelection.selectionLemmaStmt_holds hd hg P cc

/-- The transition replacement error tends to zero on the common selection event. -/
theorem limitMarkov_compactError_on_selection
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (cc : Set (ShellSequence d)) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Interfaces.Closed.isClosedCubeEvent hd hg P cc →
    ∀ c : ℝ, 0 < c → ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ (k : {m : ℤ // m ≠ 0} → ℕ) (j : OmegaReg d gamma),
      j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
      ∀ neg : Bool, let sample := if neg then Gauge.negateOmegaReg j else j
      ∀ L, isSelectedPathLaw hd hg sample L →
        ∀ (x : Vec d) (t s : ℝ≥0) (Xi : ContinuousPath (Vec d) →ᵇ ℝ) (f : Vec d →ᵇ ℝ),
          let V := Viscous.livePathLawFor hd hg sample
          Tendsto (fun nu : Ioi (0 : ℝ) =>
            ∫ w, Xi w * ((∫ u, f (u s) ∂(V nu (w t)).toMeasure) -
              ∫ u, f (u s) ∂(L (w t)).toMeasure) ∂(V nu x).toMeasure)
            (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  intro hcc c hc A hA k j hj neg sample L hL x t s Xi f V
  obtain ⟨hkill, htight⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj neg
  have hmove := selected_from_moving_cond LimitSelection.selectionLemmaStmt_holds hd hg hkill htight hL
  let F := f.compContinuous ⟨ContinuousPath.eval s, ContinuousPath.continuous_eval s⟩
  exact limitMarkov_compactError_tendsto hd hg hL hmove htight x t Xi F

/-- The selected Markov identity, its measurable extension, and the semigroup identities. -/
theorem limitMarkovStmt_holds : limitMarkovStmt :=
  limitMarkovStmt_cond LimitSelection.selectionLemmaStmt_holds

/-- The selected C₀ Feller semigroup and finite-part strong Markov property. -/
theorem selectionFellerStmt_holds : selectionFellerStmt :=
  selectionFellerStmt_cond LimitSelection.selectionLemmaStmt_holds

/-- The two signs are in Lebesgue duality and act by adjoint L² contractions. -/
theorem selectionDualityStmt_holds : selectionDualityStmt :=
  selectionDualityStmt_cond LimitSelection.selectionLemmaStmt_holds
    LimitSelection.selectionIdentificationStmt_holds

end SpontaneousStochasticity.Markov
