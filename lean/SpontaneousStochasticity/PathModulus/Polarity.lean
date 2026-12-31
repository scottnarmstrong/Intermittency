module

public import SpontaneousStochasticity.Interfaces.Pathmod
public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Markov.Assembly
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.PathModulus.HitAlmostEverywhere
import SpontaneousStochasticity.PathModulus.HolderOnSelection
import SpontaneousStochasticity.PathModulus.PolarityTransfer

/-! # Point polarity and finite-time atomlessness on the common event -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open MarkovProcess MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov
open Interfaces.Occupation Interfaces.Pathmod Interfaces.Tight
open scoped ENNReal NNReal

private theorem pathModulus_exponent_exists {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    ∃ alpha : ℝ, 0 < alpha ∧ 1 / (d : ℝ) < alpha ∧ alpha < 1 / (2 - gamma) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (0 : ℝ) < 2 - gamma := by linarith only [hg.2]
  have h₁ : 2 - gamma < d := by linarith only [hg.1, hd']
  obtain ⟨α, ha, hb⟩ := exists_between (one_div_lt_one_div_of_lt h₀ h₁)
  exact ⟨α, (one_div_pos.mpr (h₀.trans h₁)).trans ha, ha, hb⟩

/-- Positive-time polarity and both atomlessness conclusions on the occupation
event for any supplied inviscid limit family. The hypothesis is `p.occupation.modulus` (null on
occupation). -/
theorem occupationModulus_on_occupation_cond
    (h_occNull : occupationModulusNullOnOccupationStmt) :
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1),
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (C1 Creg : ℝ) (kC : ℕ), 0 < Creg → Creg * Real.sqrt gamma ≤ 1 / 4 →
        ∀ (V : OmegaReg d gamma → {r : ℝ // 0 < r} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (V j nu)) →
        ∀ (c : ℝ), 0 < c → c ≤ 1 →
        ∀ (Acc : Set (ShellSequence d)), Interfaces.Closed.isClosedCubeEvent hd hg P Acc →
        ∀ (smallExit : ℤ → ℤ → Vec d → Set (ShellSequence d)),
          (∀ m n, (d : ℤ) + 3 ≤ m - n →
            ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
              isSmallViscosityExitEvent hd hg P c m n z (smallExit m n z)) →
        ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
          let Asel := omegaSel gamma Acc (omegaTight Acc smallExit) (omegaEx k smallExit)
        ∀ (holderEvents : ℕ+ → ℕ+ → Set (ShellSequence d)),
          (∀ M l, isOccupationHolderEvent hg P hP Creg C1 kC M l (holderEvents M l)) →
          let X := fun (M l : ℕ+) => CutoffRegularity.literalCutoffDepth hP
            (Cellprob.cellDyadicViscosity l.val) C1 (1 - Creg * Real.sqrt gamma) kC (M.val : ℤ) 0
          let Aocc := omegaOcc gamma Asel X holderEvents
          ∀ (hSel : Asel ⊆ OmegaReg d gamma) (L : Asel → Vec d → PathLaw d),
            IsInviscidLimitFamily P V Asel hSel L →
          ∀ (j : Aocc) (x : Vec d),
            let sample : Asel := ⟨j.1, mem_of_mem_inter_left j.2⟩
            (∀ y : Vec d, (L sample x).toMeasure
              {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0) ∧
            ∀ T : ℝ≥0, 0 < T →
              (∀ y : Vec d, (L sample x).toMeasure {w : ContinuousPath (Vec d) | w T = y} = 0) ∧
              ∀ v : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                (L sample x).toMeasure {w : ContinuousPath (Vec d) |
                  ∀ t : Set.Icc (0 : ℝ≥0) T, w t.1 = v t} = 0 := by
  intro d inst hd cstar hcstar
  obtain ⟨gamma0, h_occNull⟩ := h_occNull d hd cstar hcstar
  refine ⟨gamma0, ?_⟩
  intro gamma hgamma hg P hP C1 Creg kC hCreg hGreg V hV c hc hc1 Acc hAcc
    smallExit hExit k hk Asel holderEvents hHolderEvents X Aocc hSel L hL j x sample
  let J : OmegaReg d gamma := ⟨sample.1, hSel sample.2⟩
  let Jneg : Asel := ⟨ShellField.negateSequence sample.1, (hL.1 sample.1).2 sample.2⟩
  have hfixed := Event.event_selectedOnEvent_of_inviscid hd hg hV hL
  have hJ : isSelectedPathLaw hd hg J (L sample) := hfixed sample
  have hJneg : isSelectedPathLaw hd hg (Gauge.negateOmegaReg J) (L Jneg) := hfixed Jneg
  have hjSel : J.1 ∈ omegaSel gamma Acc (Interfaces.Tight.omegaTight Acc smallExit) (omegaEx k smallExit) :=
    sample.2
  obtain ⟨K, hM, _⟩ := Markov.selectionFellerStmt_holds hd hg P Acc hAcc c hc hc1 smallExit hExit k hk J hjSel false (L sample) hJ
  have hInv := (Markov.selectionDualityStmt_holds hd hg P Acc hAcc c hc hc1 smallExit hExit k hk J hjSel
    (L sample) (L Jneg) hJ hJneg).1
  obtain ⟨alpha, hα₀, hαd, hα⟩ := pathModulus_exponent_exists hd hg
  have hAccSub : Asel ⊆ Acc := fun z hz =>
    (Event.event_symmetryHull_subset gamma
      (Acc ∩ Interfaces.Tight.omegaTight Acc smallExit ∩ omegaEx k smallExit) hz).1.1
  have hOcc := h_occNull gamma hgamma P hP C1 Creg kC hCreg hGreg V hV
    Acc Asel hAcc hAccSub holderEvents hHolderEvents hSel L hL j x
  have hAvoid (y : Vec d) (T : ℝ≥0) :
      (L sample x).toMeasure {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ t ≤ T ∧ w t = y} = 0 := by
    have hH := ae_localPathHolder hd hg P Acc hAcc c hc hc1
      smallExit hExit k hk J hjSel false (L sample) hJ y
    have hInitial : ∀ᵐ w ∂(L sample y).toMeasure, ∃ H : ℝ, ∀ s : ℝ≥0, s ≤ 1 →
        vecNorm (w s - w 0) ≤ H * (s : ℝ) ^ alpha := by
      filter_upwards [hH] with w hw
      obtain ⟨H, _, hhw⟩ := hw 1 alpha ⟨hα₀, hα⟩
      exact ⟨H, fun s hs => by simpa only [NNReal.coe_zero, sub_zero] using hhw 0 s zero_le hs⟩
    let E := ContinuousPath.hitsSetBy T ({y} : Set (Vec d))
    let Z := {z : Vec d | 0 < (L sample z).toMeasure E}
    have hcont := (Markov.selectionCompactUniformStmt_holds hd hg P Acc hAcc c hc hc1 smallExit hExit k hk J hjSel false
      (L sample) hJ).2.1
    have hZM : MeasurableSet Z :=
      measurableSet_lt measurable_const (pathHitsSetBy_measurable_prob hcont T isClosed_singleton)
    have hZAe := ae_pointHit_prob_eq_zero_of_holder hd hM hInv y T hαd hInitial
    have hZnull : volume Z = 0 := by
      apply compl_mem_ae_iff.mp
      exact hZAe.mono fun z hz => not_lt_of_ge hz.le
    exact measure_pointHit_positive_window_of_null_occupation hM x y T (hOcc Z hZM hZnull)
  have hPolar (y : Vec d) :
      (L sample x).toMeasure {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0 := by
    let E (n : ℕ) := {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ t ≤ (n : ℝ≥0) ∧ w t = y}
    apply measure_mono_null (t := ⋃ n, E n) _ (measure_iUnion_null_iff.mpr fun n => hAvoid y n)
    rintro w ⟨t, ht, hwy⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    exact mem_iUnion.mpr ⟨n, t, ht, by exact_mod_cast hn, hwy⟩
  refine ⟨hPolar, ?_⟩
  intro T hT
  have hTime (y : Vec d) : (L sample x).toMeasure {w : ContinuousPath (Vec d) | w T = y} = 0 :=
    nonpos_iff_eq_zero.mp ((measure_timeAtom_le_positiveHit (L sample x) y hT).trans_eq (hPolar y))
  exact ⟨hTime, fun v => nonpos_iff_eq_zero.mp
    ((measure_pathAtom_le_timeAtom (L sample x) T v).trans_eq (hTime _))⟩

/-- The occupation conclusions on the final common event. The hypothesis is `p.occupation.modulus`
(null on occupation). -/
theorem occupationModulusIvStmt_cond
    (h_occNull : occupationModulusNullOnOccupationStmt) :
    occupationModulusIvStmt := by
  intro d inst hd cstar hcstar
  obtain ⟨gamma0, hOcc⟩ := occupationModulus_on_occupation_cond h_occNull d hd cstar hcstar
  refine ⟨gamma0, ?_⟩
  intro gamma hgamma hg P hP C1 Creg kC hCreg hGreg V hV c hc hc1 Acc hAcc
    smallExit hExit k hk Asel holderEvents hHolderEvents X Aocc a S D Astar hSel hStar L hL j x sample
  let jo : Aocc := ⟨j.1, Event.event_omegaStar_subset_occ gamma a Aocc S D j.2⟩
  exact hOcc gamma hgamma P hP C1 Creg kC hCreg hGreg V hV c hc hc1 Acc hAcc smallExit hExit
    k hk holderEvents hHolderEvents hSel L hL jo x

end SpontaneousStochasticity.PathModulus
