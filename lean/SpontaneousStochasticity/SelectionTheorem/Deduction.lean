module

public import SpontaneousStochasticity.Interfaces.Pathmod
public import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Credit.Closed
import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.Event.CenteredExit
import SpontaneousStochasticity.Event.Occupation
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.LimitSelection.Selection
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.SelectionGrid.SelectionEvent
import SpontaneousStochasticity.Tight.CompactModulus
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.FullEventTightness
import SpontaneousStochasticity.Tight.SmallViscosity
import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # The common-event deduction for quenched path selection -/

public section

namespace SpontaneousStochasticity.SelectionTheorem

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Homogenization MarkovProcess MeasureTheory Set
open Interfaces Interfaces.Event Interfaces.Gridselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal

private theorem selectionRoot_smallExit_mono {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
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

/-- Almost-sure tightness uses the closed-cube event of
`07-exits.tex:330–332` at `08-limit.tex:74–76`. -/
private theorem selectionRoot_tightness_cond (h_closed : Closed.closedCubeEventExistsStmt) :
    tightnessIiStmt := by
  refine ⟨Tight.tightness_on_omega_tight, ?_⟩
  intro d hd cstar hcstar
  obtain ⟨gCC, hgCC, _, hcc⟩ := h_closed d cstar hd hcstar
  obtain ⟨gTight, hTight⟩ := Tight.tightness_ae_of_closed_cube_event_cond
    Closed.closedCubeExitTransformStmt_holds d hd cstar hcstar
  refine ⟨⟨min gCC gTight.1, lt_min hgCC gTight.2.1, (min_le_right _ _).trans gTight.2.2⟩, ?_⟩
  intro gamma hg P hP
  obtain ⟨cc, hccP⟩ := hcc gamma hg.1 (hg.2.trans (min_le_left _ _)) P hP
  exact hTight gamma ⟨hg.1, hg.2.trans (min_le_right _ _)⟩ P hP cc hccP

private theorem selectionRoot_occupationEvent
    (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (kC : ℕ) (C₁ Creg : ℝ) (g : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}),
      0 < Creg ∧ Creg * Real.sqrt g.1 ≤ 1 / 4 ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ g.1)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (cc tight ex : Set (ShellSequence d)),
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans g.2.2⟩
        let sel := omegaSel gamma cc tight ex
        MeasurableSet sel → P.toMeasure sel = 1 →
        ∃ E : ℕ+ → ℕ+ → Set (ShellSequence d),
          (∀ M l, isOccupationHolderEvent hg P hP Creg C₁ kC M l (E M l)) ∧
          let X (M l : ℕ+) := CutoffRegularity.literalCutoffDepth hP
            (Cellprob.cellDyadicViscosity l.val) C₁ (1 - Creg * Real.sqrt gamma) kC (M.val : ℤ) 0
          let occ := omegaOcc gamma sel X E
          MeasurableSet occ ∧ P.toMeasure occ = 1 ∧ occ ⊆ sel := by
  obtain ⟨kC, C₁, Creg, g, _, _, hCreg, hg, hcap, hsmall, h⟩ :=
    CutoffRegularity.cutoff_regularity d cstar hcstar
  refine ⟨kC, C₁, Creg, ⟨g, hg, hcap⟩, zero_lt_one.trans_le hCreg, hsmall, ?_⟩
  intro gamma hgamma P hP cc tight ex hg' sel hsel hsfull
  let alpha := 1 - Creg * Real.sqrt gamma
  have hsmall' : Creg * Real.sqrt gamma ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgamma.2) (zero_le_one.trans hCreg)).trans hsmall
  have ha : 0 < alpha := by dsimp only [alpha]; linarith only [hsmall']
  have hData (M l : ℕ+) :=
    h hP hgamma.2 (M.val : ℤ) 0 (Cellprob.cellDyadicViscosity l.val) alpha ha le_rfl
  have hE (M l : ℕ+) : ∃ E, isOccupationHolderEvent hg' P hP Creg C₁ kC M l E := by
    obtain ⟨_, _, _, _, _, hgood⟩ := hData M l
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
  obtain ⟨hm, hfull, hsub, _⟩ := SpontaneousStochasticity.Event.occupationModulusOccEventStmt_cond
    cstar Creg C₁ kC (zero_lt_one.trans_le hCreg) gamma hg' hsmall' P hP cc tight ex hsel hsfull
    (fun M l => (hData M l).2.2.1) (fun M l => (hData M l).2.2.2.2.1) E hE
  exact ⟨E, hE, hm, hfull, hsub⟩

/-- Common-event deduction at `02-ideas.tex:386–388`.
The interface inputs are the event clause of `p.closed.cube` (`08-limit.tex:74–76`),
`p.selection` (compact uniform) on the selection event (`08-limit.tex:91–94`), and `p.selection`(ii)
and `p.occupation.modulus`(iv) on the common event (`02-ideas.tex:387`, `08-limit.tex:300–302`). -/
theorem selectionDeduction_cond
    (h_closed : Closed.closedCubeEventExistsStmt)
    (h_compact : selectionCompactUniformStmt)
    (h_ii : selectionIiStmt)
    (h_polar : Pathmod.occupationModulusIvStmt) :
    Selectroot.selectionStmt := by
  classical
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  have h_sel : selectionSelectionEventStmt := @SelectionGrid.selectionSelectionEventStmt_cond
    Tight.omegaTightStmt_cond (selectionRoot_tightness_cond h_closed)
  obtain ⟨gCC, hgCC, hcapCC, hcc⟩ := h_closed d cstar hd hcstar
  obtain ⟨gEx, hex⟩ := Tight.tight_small_viscosity_of_closed_cube_event_cond
    Closed.closedCubeExitTransformStmt_holds d hd cstar hcstar
  obtain ⟨kC, C₁, Creg, gOcc, hregPos, hregSmall, hocc⟩ :=
    selectionRoot_occupationEvent d cstar hcstar
  obtain ⟨cD, CD, delta, regD, siteD, ep, gD, hcD, hCD, _, hD⟩ :=
    SpontaneousStochasticity.Event.event_centeredExit_of_finite d hd cstar hcstar
  obtain ⟨a, _, hstar⟩ :=
    SpontaneousStochasticity.Event.limitEventStmt_cond d hd cstar hcstar cD CD hcD hCD
  obtain ⟨gPolar, hPolar⟩ := h_polar d hd cstar hcstar
  let gSelection := min (min gCC gEx.1) (min gOcc.1 gD.1)
  let g := min gSelection gPolar.1
  have hgSelection : g ≤ gSelection := min_le_left _ _
  have hgPolar : g ≤ gPolar.1 := min_le_right _ _
  have hg1 : g ≤ gCC := hgSelection.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hg2 : g ≤ gEx.1 := hgSelection.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hg3 : g ≤ gOcc.1 := hgSelection.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg4 : g ≤ gD.1 := hgSelection.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgSelectionPos : 0 < gSelection :=
    lt_min (lt_min hgCC gEx.2.1) (lt_min gOcc.2.1 gD.2.1)
  refine ⟨⟨g, lt_min hgSelectionPos gPolar.2.1, hg1.trans hcapCC⟩, ?_⟩
  intro gamma hgamma P hP
  let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans (hg1.trans hcapCC)⟩
  obtain ⟨cc, hccP⟩ := hcc gamma hgamma.1 (hgamma.2.trans hg1) P hP
  obtain ⟨cEx, hcEx, hEx⟩ := hex gamma ⟨hgamma.1, hgamma.2.trans hg2⟩
  obtain ⟨A, _, hA⟩ := hEx P hP cc hccP
  let c := min cEx 1
  have hc : 0 < c := lt_min hcEx zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hGrid (m n : ℤ) (hmn : (d : ℤ) + 3 ≤ m - n) (z : Vec d)
      (hz : z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2))) :
      isSmallViscosityExitEvent hd hg P c m n z (A m n z) :=
    selectionRoot_smallExit_mono hd hg P (min_le_left _ _) (hA m n hmn z hz)
  have hkExists (m : {m : ℤ // m ≠ 0}) :=
    SelectionGrid.limitGridGapExistsUnique d c hc m.1 m.2
  let k (m : {m : ℤ // m ≠ 0}) := (hkExists m).exists.choose
  have hk (m : {m : ℤ // m ≠ 0}) : isLimitGridGap d c m.1 (k m) :=
    (hkExists m).exists.choose_spec
  let tight := omegaTight cc A
  let ex := omegaEx k A
  let sel := omegaSel gamma cc tight ex
  obtain ⟨hselM, hselFull, _, hselSign, _, hselReg, hselPremises⟩ :=
    h_sel hd gamma cstar hg P hP cc hccP c hc hc1 A hGrid k hk
  obtain ⟨E, hE, hoccM, hoccFull, hoccSub⟩ :=
    hocc gamma ⟨hgamma.1, hgamma.2.trans hg3⟩ P hP cc tight ex hselM hselFull
  let X (M l : ℕ+) := CutoffRegularity.literalCutoffDepth hP
    (Cellprob.cellDyadicViscosity l.val) C₁ (1 - Creg * Real.sqrt gamma) kC (M.val : ℤ) 0
  let occ := omegaOcc gamma sel X E
  let S := centeredDyadicExitThreshold P hP delta regD siteD ep
  let D (m : ℤ) (l : ℕ+) := OmegaReg d gamma ∩ {j | S m l j < ⊤}
  have hdyad (m : ℤ) (l : ℕ+) := hD gamma ⟨hgamma.1, hgamma.2.trans hg4⟩ P hP m l
  let star := omegaStar gamma a occ S D
  obtain ⟨hstarM, hstarFull, hstarSign, _, hstarSub, _⟩ := hstar gamma hg
    P hP occ hoccM hoccFull delta regD siteD ep (fun m l => (hdyad m l).1)
    (fun m l => (hdyad m l).2.1) D (fun m l => (hdyad m l).2.2)
  have hstarSel : star ⊆ sel := fun _ hj => hoccSub (hstarSub hj).1
  have hstarReg : star ⊆ OmegaReg d gamma := hstarSel.trans hselReg
  have hExists (j : sel) := LimitSelection.selectedPathLawExistsUnique hd hg
    ⟨j.1, hselReg j.2⟩ (hselPremises j false).1 (hselPremises j false).2
  let Lsel (j : sel) := (hExists j).exists.choose
  have hLsel : selectedOnEvent hd hg hselReg Lsel := fun j => (hExists j).exists.choose_spec
  let V := Viscous.livePathLawFor (d := d) hd hg
  have hV : ∀ j nu, IsViscousPathFamily hg j nu (V j nu) :=
    Viscous.livePathLawFor_isViscousPathFamily hd hg
  have hlimSel : IsInviscidLimitFamily P V sel hselReg Lsel :=
    ⟨hselSign, hselM, hselFull, fun j =>
      (h_compact hd hg P cc hccP c hc hc1 A hGrid k hk
        ⟨j.1, hselReg j.2⟩ j.2 false (Lsel j) (hLsel j)).2.2⟩
  let L (j : star) := Lsel ⟨j.1, hstarSel j.2⟩
  have hL : selectedOnEvent hd hg hstarReg L := fun j => hLsel ⟨j.1, hstarSel j.2⟩
  have hmeas := SpontaneousStochasticity.Event.selectionMeasurableStmt_cond
    hd gamma a hg occ S D hstarReg false L hL
  have hMarkov := h_ii hd hg P cc hccP c hc hc1 A hGrid k hk a occ hoccSub S D hstarReg L hL
  have hsmall : Creg * Real.sqrt gamma ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgamma.2.trans hg3)) hregPos.le).trans hregSmall
  have hPstar := hPolar gamma ⟨hgamma.1, hgamma.2.trans hgPolar⟩ P hP C₁ Creg kC hregPos hsmall V hV c hc hc1
    cc hccP A hGrid k hk E hE a S D hselReg hstarSel Lsel hlimSel
  refine ⟨V, hV, star, hstarReg, L, ⟨hstarSign, hstarM, hstarFull, fun j => (hMarkov j).2.2.1⟩,
    hmeas, fun j => ?_⟩
  obtain ⟨hstart, hcont, _, hFeller⟩ := hMarkov j
  exact ⟨hstart, hcont, hFeller, fun x T hT => ((hPstar j x).2 T hT).2,
    fun x => (hPstar j x).1⟩

end SpontaneousStochasticity.SelectionTheorem

namespace SpontaneousStochasticity.Interfaces.Selectroot

/-- Theorem 1.1 at `01-introduction.tex:97–108`, by the deduction at
`02-ideas.tex:386–388`. Its hypotheses are the closed-cube event (`08-limit.tex:74–76`),
`p.selection` (compact uniform) (`08-limit.tex:91–94`), and `p.selection`(ii) and
`p.occupation.modulus`(iv) (`02-ideas.tex:387`). -/
theorem selectionStmt_cond
    (h_closed : Closed.closedCubeEventExistsStmt)
    (h_compact : Markov.selectionCompactUniformStmt)
    (h_ii : Event.selectionIiStmt)
    (h_polar : Pathmod.occupationModulusIvStmt) :
    selectionStmt :=
  SelectionTheorem.selectionDeduction_cond h_closed h_compact h_ii h_polar

end SpontaneousStochasticity.Interfaces.Selectroot
