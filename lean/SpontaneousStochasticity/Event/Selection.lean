module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Closed.ExitTransform
import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.Event.CenteredExit
import SpontaneousStochasticity.Event.Occupation
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.LimitSelection.Selection
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.SelectionGrid.SelectionEvent
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.SmallViscosity
import SpontaneousStochasticity.Tight.TightnessRoots

/-! # The common selection event and its laws -/

public section

namespace SpontaneousStochasticity.Event

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open scoped ENNReal

private theorem event_smallViscosityExit_mono {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {c c' : ℝ} (hc : c' ≤ c) {m n : ℤ} {z : Vec d} {A : Set (ShellSequence d)}
    (hA : isSmallViscosityExitEvent hd hg P c m n z A) :
    isSmallViscosityExitEvent hd hg P c' m n z A := by
  have hscale : 0 ≤ (3 : ℝ) ^ (m - n) := (zpow_pos zero_lt_three _).le
  have hmul := mul_le_mul_of_nonneg_right hc hscale
  have hneg : -c * (3 : ℝ) ^ (m - n) ≤ -c' * (3 : ℝ) ^ (m - n) := by
    simpa only [neg_mul] using neg_le_neg hmul
  obtain ⟨hm, hp, hreg, h⟩ := hA
  refine ⟨hm, (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hneg)) _).trans hp,
    hreg, ?_⟩
  intro j
  obtain ⟨⟨nu₀, hpos, hcap, hEarly⟩, hLimit⟩ := h j
  refine ⟨⟨nu₀, hpos, hcap, ?_⟩, ?_⟩
  · intro neg x hx nu hnu t ht
    exact (hEarly neg x hx nu hnu t ht).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_left hmul _)))
  · intro neg
    obtain ⟨f, v, hf, hv, hbound⟩ := hLimit neg
    refine ⟨f, v, hf, hv, fun x hx => (hbound x hx).trans (Real.exp_le_exp.mpr ?_)⟩
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonpos_left hmul (by norm_num)

private theorem event_selection_occupation
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ g : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (_hg : 0 < gamma ∧ gamma ≤ g.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ cc tight ex : Set (ShellSequence d),
        let sel := omegaSel gamma cc tight ex
        MeasurableSet sel → P.toMeasure sel = 1 →
        ∃ occ, MeasurableSet occ ∧ P.toMeasure occ = 1 ∧ occ ⊆ sel := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨kC, C₁, Creg, g, _, _, hCreg, hg, hcap, hsmall, h⟩ :=
    CutoffRegularity.cutoff_regularity d cstar hcstar
  refine ⟨⟨g, hg, hcap⟩, ?_⟩
  intro gamma hgamma P hP cc tight ex sel hsel hsfull
  let alpha := 1 - Creg * Real.sqrt gamma
  have hγsmall : Creg * Real.sqrt gamma ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgamma.2) (zero_le_one.trans hCreg)).trans hsmall
  have ha : 0 < alpha := by dsimp only [alpha]; linarith only [hγsmall]
  let X (M l : ℕ+) := CutoffRegularity.literalCutoffDepth hP (Cellprob.cellDyadicViscosity l.val)
    C₁ alpha kC (M.val : ℤ) 0
  have hregData (M l : ℕ+) :=
    h hP hgamma.2 (M.val : ℤ) 0 (Cellprob.cellDyadicViscosity l.val) alpha ha le_rfl
  have hE (M l : ℕ+) : ∃ E, isOccupationHolderEvent
      ⟨hgamma.1, hgamma.2.trans hcap⟩ P hP Creg C₁ kC M l E := by
    obtain ⟨_, _, _, _, _, hgood⟩ := hregData M l
    obtain ⟨E, hfull, hEm, hE⟩ := hgood.exists_measurable_mem
    refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).mp hfull,
      fun j hj => (hE j hj).2.choose, ?_⟩
    intro j neg
    obtain ⟨_, hj⟩ := (hE j.1 j.2).2
    cases neg <;> dsimp only
    · intro L hL f hf u hu V hV
      exact (hj true L hL f hf u hu V hV).1
    · intro L hL f hf u hu V hV
      exact (hj false L hL f hf u hu V hV).1
  choose E hE using hE
  obtain ⟨hm, hfull, hsub, _⟩ := occupationModulusOccEventStmt_cond
    (d := d) cstar Creg C₁ kC (zero_lt_one.trans_le hCreg) gamma ⟨hgamma.1, hgamma.2.trans hcap⟩ hγsmall
    P hP cc tight ex hsel hsfull (fun M l => (hregData M l).2.2.1)
    (fun M l => (hregData M l).2.2.2.2.1) E hE
  exact ⟨omegaOcc gamma sel X E, hm, hfull, hsub⟩

/-- Selection on a single symmetric event. The hypotheses are the statements `p.rate`(ii),
`p.closed.cube`, `p.selection` (compact uniform), `p.selection` (feller) and `p.selection`
(duality). -/
theorem selectionPropStmt_cond (h_rate : Interfaces.Bilinear.rateIIStmt)
    (h_closed : Interfaces.Closed.closedCubeStmt) (h_compact : selectionCompactUniformStmt)
    (h_feller : selectionFellerStmt) (h_duality : selectionDualityStmt) :
    selectionPropStmt := by
  classical
  have h_exit := Closed.closedCubeExitTransformStmt_cond
  have h_sel : selectionSelectionEventStmt :=
    @SelectionGrid.selectionSelectionEventStmt_cond Tight.omegaTightStmt_cond
      (Tight.tightnessIiStmt_cond h_rate h_closed h_exit)
  refine ⟨LimitSelection.selectionConditionalStmt_cond h_sel, ?_⟩
  intro d hd cstar hcstar c C hc _hC
  let : NeZero d := ⟨by omega⟩
  obtain ⟨kappa, hkappa⟩ := h_rate d cstar hd hcstar
  obtain ⟨gCC, hgCC, hcapCC, hcc⟩ := h_closed d cstar hd hcstar kappa hkappa
  obtain ⟨gEx, hex⟩ := Tight.tight_small_viscosity_of_closed_cube_event_cond
    h_exit d hd cstar hcstar
  obtain ⟨gOcc, hocc⟩ := event_selection_occupation d hd cstar hcstar
  obtain ⟨cD, CD, deltaD, regD, siteD, epD, gD, hcD, hCD, _, hD⟩ :=
    event_centeredExit_of_finite d hd cstar hcstar
  obtain ⟨aD, _, hstar⟩ := limitEventStmt_cond d hd cstar hcstar cD CD hcD hCD
  let g := min (min gCC gEx.1) (min gOcc.1 gD.1)
  have hg1 : g ≤ gCC := (min_le_left _ _).trans (min_le_left _ _)
  have hg2 : g ≤ gEx.1 := (min_le_left _ _).trans (min_le_right _ _)
  have hg3 : g ≤ gOcc.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hg4 : g ≤ gD.1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨3 / c, ⟨g, lt_min (lt_min hgCC gEx.2.1) (lt_min gOcc.2.1 gD.2.1),
    hg1.trans hcapCC⟩, by positivity, ?_⟩
  intro gamma hg P hP delta Creg C₀ ep S hS htail hsmall
  obtain ⟨cc, hccP⟩ := (hcc gamma hg.1 (hg.2.trans hg1)).1 P hP
  obtain ⟨cEx, hcEx, hEx⟩ := hex gamma ⟨hg.1, hg.2.trans hg2⟩
  obtain ⟨A, _, hA⟩ := hEx P hP cc hccP
  let cGrid := min cEx 1
  have hcGrid : 0 < cGrid := lt_min hcEx zero_lt_one
  have hcGrid1 : cGrid ≤ 1 := min_le_right _ _
  have hGrid (m n : ℤ) (hmn : (d : ℤ) + 3 ≤ m - n) (z : Vec d)
      (hz : z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2))) :
      isSmallViscosityExitEvent hd hsmall P cGrid m n z (A m n z) :=
    event_smallViscosityExit_mono hd hsmall P (min_le_left _ _) (hA m n hmn z hz)
  have hkExists (m : {m : ℤ // m ≠ 0}) :=
    SelectionGrid.limitGridGapExistsUnique d cGrid hcGrid m.1 m.2
  let k (m : {m : ℤ // m ≠ 0}) := (hkExists m).exists.choose
  have hk (m : {m : ℤ // m ≠ 0}) : isLimitGridGap d cGrid m.1 (k m) :=
    (hkExists m).exists.choose_spec
  let tight := omegaTight cc A
  let ex := omegaEx k A
  let sel := omegaSel gamma cc tight ex
  obtain ⟨hselM, hselFull, _, _, _, hselReg, hselPremises⟩ :=
    h_sel hd gamma cstar hsmall P hP cc hccP cGrid hcGrid hcGrid1 A hGrid k hk
  obtain ⟨occ, hoccM, hoccFull, hoccSub⟩ :=
    hocc gamma ⟨hg.1, hg.2.trans hg3⟩ P hP cc tight ex hselM hselFull
  let SD := centeredDyadicExitThreshold P hP deltaD regD siteD epD
  have hdyad (m : ℤ) (l : ℕ+) := hD gamma ⟨hg.1, hg.2.trans hg4⟩ P hP m l
  let D (m : ℤ) (l : ℕ+) := OmegaReg d gamma ∩ {j | SD m l j < ⊤}
  obtain ⟨hlogM, hlogFull⟩ := event_threshold_log_bound P S c C hc hS htail
  let occ' := occ ∩ {j | limitThresholdLogBound (3 / c) S j}
  have hocc'M : MeasurableSet occ' := hoccM.inter hlogM
  have hocc'Full : P.toMeasure occ' = 1 := by
    apply (mem_ae_iff_prob_eq_one hocc'M).mp
    have ho : ∀ᵐ j ∂P.toMeasure, j ∈ occ := (mem_ae_iff_prob_eq_one hoccM).mpr hoccFull
    have hl : ∀ᵐ j ∂P.toMeasure, limitThresholdLogBound (3 / c) S j :=
      (mem_ae_iff_prob_eq_one hlogM).mpr hlogFull
    exact ho.and hl
  let star := omegaStar gamma aD occ' SD D
  obtain ⟨hstarM, hstarFull, hsign, hdilate, hstarSub, _⟩ := hstar gamma hsmall
    P hP occ' hocc'M hocc'Full deltaD regD siteD epD
    (fun m l => (hdyad m l).1) (fun m l => (hdyad m l).2.1) D (fun m l => (hdyad m l).2.2)
  have hstarSel : star ⊆ sel := fun _ hj => hoccSub (hstarSub hj).1.1
  have hreg : star ⊆ OmegaReg d gamma := hstarSel.trans hselReg
  have hprem (j : star) := hselPremises ⟨j.1, hstarSel j.2⟩ false
  have hExists (j : star) := LimitSelection.selectedPathLawExistsUnique hd hsmall
    ⟨j.1, hreg j.2⟩ (hprem j).1 (hprem j).2
  let L (j : star) := (hExists j).exists.choose
  have hL : selectedOnEvent hd hsmall hreg L := fun j => (hExists j).exists.choose_spec
  have hproperties (j : star) := h_compact hd hsmall P cc hccP cGrid hcGrid hcGrid1 A hGrid k hk
    ⟨j.1, hreg j.2⟩ (hstarSel j.2) false (L j) (hL j)
  refine ⟨star, hreg, hsign, L, ⟨hstarM, hstarFull, hsign, hdilate, hreg,
    fun _ hj => (hstarSub hj).1.2⟩, hL, hprem, ?_, ?_, ?_⟩
  · refine ⟨fun j => ⟨(hproperties j).1, (hproperties j).2.1⟩,
      ⟨hsign, hstarM, hstarFull, fun j => (hproperties j).2.2⟩, ?_⟩
    intro j
    exact h_feller hd hsmall P cc hccP cGrid hcGrid hcGrid1 A hGrid k hk
      ⟨j.1, hreg j.2⟩ (hstarSel j.2) false (L j) (hL j)
  · intro j
    let j' : star := ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩
    exact (h_duality hd hsmall P cc hccP cGrid hcGrid hcGrid1 A hGrid k hk
      ⟨j.1, hreg j.2⟩ (hstarSel j.2) (L j) (L j') (hL j) (hL j')).1
  · exact selectionMeasurableStmt_cond hd gamma aD hsmall occ' SD D hreg false L hL

end SpontaneousStochasticity.Event
