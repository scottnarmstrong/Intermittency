module

public import SpontaneousStochasticity.Markov.Selection
import SpontaneousStochasticity.Markov.CompactError
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable

/-! # The uniform path-test and transition-replacement estimates -/

public section

namespace SpontaneousStochasticity.Markov

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- Bounded continuous path-test expectations converge uniformly on compact
sets of starts on the common selection event. Hypothesis: the statement of `l.selection`. -/
theorem limitUniformPathTest_on_selection_cond (h_select : selectionLemmaStmt)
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
              ∫ w, F w ∂(L x).toMeasure| < eps := by
  intro hcc c hc A hA k j hj neg sample L hL F K hK eps heps
  obtain ⟨hkill, htight⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj neg
  have hmove := selected_from_moving_cond h_select hd hg hkill htight hL
  exact limitUniformPathTest hd hg hL hmove F K hK eps heps

/-- The compact-error estimate with the supremum of the transition difference
on the compact set and the supremum of the tail over positive viscosities
at most one. -/
theorem limitMarkov_compactError_sup {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hL : Continuous L)
    (x : Vec d) (t s : ℝ≥0) (Xi : ContinuousPath (Vec d) →ᵇ ℝ)
    (f : Vec d →ᵇ ℝ) (K : Set (Vec d)) (hK : IsCompact K)
    (nu : Ioi (0 : ℝ)) (hnu : nu.1 ≤ 1) :
    let V := Viscous.livePathLawFor hd hg j
    let diff (y : Vec d) :=
      (∫ u, f (u s) ∂(V nu y).toMeasure) - ∫ u, f (u s) ∂(L y).toMeasure
    let tail (mu : {mu : Ioi (0 : ℝ) // mu.1 ≤ (1 : ℝ)}) :=
      ((V mu.1 x).toMeasure {w | w t ∉ K}).toReal
    |∫ w, Xi w * diff (w t) ∂(V nu x).toMeasure| ≤
      ‖Xi‖ * (sSup ((fun y => |diff y|) '' K) + 2 * ‖f‖ * sSup (range tail)) := by
  intro V diff tail
  let F := f.compContinuous ⟨ContinuousPath.eval s, ContinuousPath.continuous_eval s⟩
  let B := sSup ((fun y => |diff y|) '' K)
  have hbd : BddAbove ((fun y => |diff y|) '' K) := by
    refine ⟨2 * ‖F‖, ?_⟩
    rintro a ⟨y, _, rfl⟩
    change |diff y| ≤ _
    rw [← Real.norm_eq_abs]
    change ‖(∫ u, F u ∂(V nu y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (norm_pathLaw_integral_le (V nu y) F) (norm_pathLaw_integral_le (L y) F)
  have hlocal (y : Vec d) (hy : y ∈ K) : |diff y| ≤ B :=
    le_csSup hbd (mem_image_of_mem _ hy)
  have hB : 0 ≤ B := by
    rcases K.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [B, h]
    · exact (abs_nonneg _).trans (hlocal y hy)
  have hp (mu : {mu : Ioi (0 : ℝ) // mu.1 ≤ (1 : ℝ)}) : tail mu ≤ 1 := by
    simpa only [tail, ENNReal.toReal_one] using (ENNReal.toReal_mono (by simp)
      (prob_le_one (μ := (V mu.1 x).toMeasure) (s := {w | w t ∉ K})))
  have ht : tail ⟨nu, hnu⟩ ≤ sSup (range tail) :=
    le_csSup ⟨1, fun _ ⟨mu, hmu⟩ => hmu ▸ hp mu⟩ (mem_range_self _)
  have hF : ‖F‖ ≤ ‖f‖ := f.norm_compContinuous_le _
  have hVm : @Measurable _ _ inferInstance (borel (PathLaw d)) (V nu) :=
    (Viscous.measurable_uncurry_viscousPathLaw hd hg nu).comp
      (measurable_const.prodMk measurable_id)
  rw [← Real.norm_eq_abs]
  refine (limitMarkov_compactError_bound (V nu) L hVm hL x t Xi F K hK B hB
    (fun y hy => by rw [Real.norm_eq_abs]; exact hlocal y hy)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ B) (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity)) ht
    ENNReal.toReal_nonneg (by positivity)

end SpontaneousStochasticity.Markov
