module

public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Tight.OneViscosity
import SpontaneousStochasticity.Tight.ThresholdEvent
import SpontaneousStochasticity.Tight.TransformLimit
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common small-viscosity estimate on a given closed-cube event -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces Interfaces.Tight Threshold
open scoped ENNReal NNReal

/-- On a supplied full closed-cube event, the threshold construction gives
the event and both conclusions of Proposition 2.6(i). The hypothesis is the statement of
`p.closed.cube` (exit transform). -/
theorem tight_small_viscosity_of_closed_cube_event_cond
    (h_exit : Closed.closedCubeExitTransformStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1),
        ∃ c : ℝ, 0 < c ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            ∀ cc : Set (ShellSequence d),
              (letI : NeZero d := ⟨by omega⟩
               Closed.isClosedCubeEvent hd ⟨hg.1, hg.2.trans g₀.2.2⟩ P cc) →
              ∃ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
                (∀ m n z, A m n z ⊆ cc) ∧
                ∀ (m n : ℤ), (d : ℤ) + 3 ≤ m - n →
                  ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
                    isSmallViscosityExitEvent hd ⟨hg.1, hg.2.trans g₀.2.2⟩ P c m n z (A m n z) := by
  classical
  obtain ⟨c₁, u₀, g, hc₁, hu₀, hfixed⟩ := tight_one_viscosity d hd cstar hcstar
  obtain ⟨g', hg', hrate⟩ := exists_exitThresholdRate_ge 1 zero_lt_one
  let g₀ := min g.1 g'
  refine ⟨⟨g₀, lt_min g.2.1 hg', (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro gamma hg
  have hg1 : gamma ≤ g.1 := hg.2.trans (min_le_left _ _)
  have hg'1 : gamma ≤ g' := hg.2.trans (min_le_right _ _)
  have hγ : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg1.trans g.2.2⟩
  obtain ⟨c₂, hc₂, hthreshold⟩ := hfixed gamma ⟨hg.1, hg1⟩
  let c := min c₁ (c₂ / 4)
  have hc : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨c, hc, ?_⟩
  intro P hP cc hcc
  obtain ⟨D, S, hDS⟩ := hthreshold P hP
  refine ⟨fun m n z => tightnessExitEvent gamma cc D S u₀ m n z, fun _ _ _ _ h => h.1.1, ?_⟩
  intro m n hmn z hz
  let : NeZero d := ⟨by omega⟩
  choose p hp using hz
  have hcoord : z = fun i => (3 : ℝ) ^ (m - 2) * (p i : ℝ) := funext hp
  subst z
  let z : Vec d := fun i => (3 : ℝ) ^ (m - 2) * (p i : ℝ)
  let L : ℝ := (3 : ℝ) ^ (m - n)
  have hL : 0 < L := by dsimp [L]; positivity
  let A := tightnessExitEvent gamma cc D S u₀ m n z
  have hAcc : A ⊆ cc := fun _ h => h.1.1
  let a := Real.exp (-c₂ * L)
  let b := Real.exp (-(c₂ / 2) * L)
  have hab : a < b := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith only [hc₂]) hL)
  let failure := ENNReal.ofReal (Real.exp (-(c₁ * exitThresholdRate gamma * L)))
  have hE (nu : {r : ℝ // 0 < r}) :
      1 - failure ≤ P.toMeasure {j | S nu m z j ≤ ENNReal.ofReal (u₀ * L)} := by
    obtain ⟨_, _, hm, h⟩ := hDS nu m z
    have hmeas : MeasurableSet {j | S nu m z j ≤ ENNReal.ofReal (u₀ * L)} :=
      measurableSet_le hm measurable_const
    have hcompl : P.toMeasure {j | S nu m z j ≤ ENNReal.ofReal (u₀ * L)}ᶜ ≤ failure := by
      simpa only [compl_ofPred, not_le, failure, L] using (h n hmn).1
    rw [prob_compl_eq_one_sub hmeas] at hcompl
    exact tsub_le_iff_tsub_le.mp hcompl
  obtain ⟨hAm, hpA, hqA⟩ := tight_threshold_event_measure P gamma cc hcc.1 hcc.2.1 D S u₀ m n z
    (1 - failure) (fun nu => ⟨(hDS nu m z).1, (hDS nu m z).2.1⟩)
    (fun nu => ⟨(hDS nu m z).2.2.1, hE nu⟩)
  have hc' : c ≤ c₁ * exitThresholdRate gamma :=
    (min_le_left _ _).trans (le_mul_of_one_le_right hc₁.le (hrate gamma hg.1 hg'1))
  have hfail : failure ≤ ENNReal.ofReal (Real.exp (-c * L)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hc' hL.le)))
  have hprob := (tsub_le_tsub_left hfail 1).trans (hpA.trans hqA)
  refine ⟨hAm, hprob, hAcc.trans hcc.2.2.1, ?_⟩
  intro j
  let reg : OmegaReg d gamma := ⟨j.1, hcc.2.2.1 (hAcc j.2)⟩
  let nu (l : ℕ+) : {r : ℝ // 0 < r} :=
    ⟨(2 : ℝ) ^ (-(l.val : ℤ)) * (3 : ℝ) ^ (gamma * n), by positivity⟩
  let E := {l | S (nu l) m z j.1 ≤ ENNReal.ofReal (u₀ * L)}
  have hfreq : ∃ᶠ l in atTop, l ∈ E := j.2.2
  have hcap (l : ℕ+) : (nu l).1 ≤ (3 : ℝ) ^ (gamma * n) :=
    mul_le_of_le_one_left (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  obtain ⟨hlim, nu₀, hnu₀, hnu₀cap, hearly⟩ :=
    tight_transform_limit_cond h_exit hd hγ P hP cc hcc reg (hAcc j.2) m n p hab E hfreq
      (fun l hl negative x hx => by
        have hD : j.1 ∈ D (nu l) m z := mem_iInter.mp j.2.1.2 l
        obtain ⟨_, h⟩ := ((hDS (nu l) m z).2.2.2 n hmn).2 (hcap l) j.1 hD hl
        exact h negative x hx)
  have hc₂' : c ≤ c₂ / 4 := min_le_right _ _
  have hlam : 0 ≤ tightnessDiscount gamma n := by unfold tightnessDiscount; positivity
  have hQ : IsOpen (openCube z ((3 : ℝ) ^ m)) := by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.isOpen_ball
  constructor
  · refine ⟨nu₀, hnu₀, hnu₀cap, ?_⟩
    intro negative x hx v hv t _ sample
    have hmarkov := tight_measure_early_exit_le
      (Viscous.livePathLawFor hd hγ sample v x) _ hQ hlam t _ (hearly negative x hx v hv)
    exact hmarkov.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hc₂' hL.le, mul_nonneg hc₂.le hL.le])))
  · intro negative sample
    obtain ⟨f, v, hf, hv, htrans⟩ := hlim negative
    refine ⟨f, v, hf, hv, fun x hx => (htrans x hx).trans (Real.exp_le_exp.mpr ?_)⟩
    linarith only [mul_le_mul_of_nonneg_right hc₂' hL.le, mul_nonneg hc₂.le hL.le]

end SpontaneousStochasticity.Tight
