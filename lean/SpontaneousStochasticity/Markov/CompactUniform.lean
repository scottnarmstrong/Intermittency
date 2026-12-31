module

public import SpontaneousStochasticity.Interfaces.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Compact-uniform convergence for the selected continuous-path laws -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov
open scoped BoundedContinuousFunction Topology

private theorem markov_exists_decreasing_viscosities {X : Type*}
    (p : ℕ → Ioi (0 : ℝ) → X → Prop)
    (hp : ∀ (n : ℕ) (b : ℝ), 0 < b → ∃ nu : Ioi (0 : ℝ), nu.1 < b ∧ ∃ x, p n nu x) :
    ∃ (nu : ℕ → Ioi (0 : ℝ)) (x : ℕ → X), Antitone (fun n => (nu n).1) ∧
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) ∧ ∀ n, p n (nu n) (x n) := by
  classical
  let bound (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hbound (n : ℕ) : 0 < bound n := by dsimp [bound]; positivity
  let step (n : ℕ) (b : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
    (hp n (min b.1 (bound n)) (lt_min b.2 (hbound n))).choose
  have hstep (n : ℕ) (b : Ioi (0 : ℝ)) :
      (step n b).1 < min b.1 (bound n) ∧ ∃ x, p n (step n b) x :=
    (hp n (min b.1 (bound n)) (lt_min b.2 (hbound n))).choose_spec
  let nu : ℕ → Ioi (0 : ℝ) :=
    Nat.rec (step 0 ⟨1, zero_lt_one⟩) (fun n prev => step (n + 1) prev)
  have hnu (n : ℕ) : (nu n).1 < bound n ∧ ∃ x, p n (nu n) x := by
    cases n with
    | zero =>
      exact ⟨(hstep 0 ⟨1, zero_lt_one⟩).1.trans_le (min_le_right ..),
        (hstep 0 ⟨1, zero_lt_one⟩).2⟩
    | succ n =>
      exact ⟨(hstep (n + 1) (nu n)).1.trans_le (min_le_right ..), (hstep (n + 1) (nu n)).2⟩
  choose x hx using fun n => (hnu n).2
  refine ⟨nu, x, antitone_nat_of_succ_le fun n => ?_, ?_, hx⟩
  · exact (hstep (n + 1) (nu n)).1.le.trans (min_le_left ..)
  · exact tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (nu n).2.le) (fun n => (hnu n).1.le)

private theorem markov_continuous_of_moving {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [PseudoMetricSpace Y]
    (V : Ioi (0 : ℝ) → X → Y) (L : X → Y)
    (hfixed : ∀ x, Tendsto (fun nu => V nu x) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (L x)))
    (hmoving : ∀ (x : X) (xn : ℕ → X) (nu : ℕ → Ioi (0 : ℝ)),
      Tendsto xn atTop (𝓝 x) → Antitone (fun n => (nu n).1) →
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      Tendsto (fun n => V (nu n) (xn n)) atTop (𝓝 (L x))) : Continuous L := by
  rw [continuous_iff_seqContinuous]
  intro xn x hx
  let nu0 (n : ℕ) : Ioi (0 : ℝ) := ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hnu0 : Tendsto nu0 atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (nu0 n).2⟩)
  obtain ⟨nu, _, hanti, hzero, happ⟩ :=
    markov_exists_decreasing_viscosities
      (fun n nu (_ : Unit) => dist (V nu (xn n)) (L (xn n)) < 1 / ((n : ℝ) + 1))
      (fun n b hb => by
        have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hb)
        have hnear := (Metric.tendsto_nhds.mp ((hfixed (xn n)).comp hnu0)) _
          (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 1))
        obtain ⟨k, hk, hk'⟩ := (hsmall.and hnear).exists
        exact ⟨nu0 k, hk, (), hk'⟩)
  have hlim := hmoving x xn nu hx hanti hzero
  rw [Metric.tendsto_nhds]
  intro eps heps
  have hhalf : 0 < eps / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hlim _ hhalf,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hhalf)] with n hn hn'
  calc
    dist (L (xn n)) (L x) ≤ dist (L (xn n)) (V (nu n) (xn n)) +
        dist (V (nu n) (xn n)) (L x) := dist_triangle ..
    _ < eps := by
      rw [dist_comm (L (xn n)) (V (nu n) (xn n))]
      linarith only [happ n, hn, hn']

private theorem markov_compact_uniform_of_moving {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [PseudoMetricSpace Y]
    (V : Ioi (0 : ℝ) → X → Y) (L : X → Y) (hL : Continuous L)
    (hmoving : ∀ (x : X) (xn : ℕ → X) (nu : ℕ → Ioi (0 : ℝ)),
      Tendsto xn atTop (𝓝 x) → Antitone (fun n => (nu n).1) →
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      Tendsto (fun n => V (nu n) (xn n)) atTop (𝓝 (L x)))
    (K : Set X) (hK : IsCompact K) (eps : ℝ) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ nu : Ioi (0 : ℝ), nu.1 < delta →
      ∀ x ∈ K, dist (V nu x) (L x) < eps := by
  classical
  by_contra h
  push Not at h
  obtain ⟨nu, xn, hanti, hzero, hbad⟩ :=
    markov_exists_decreasing_viscosities
      (fun _ nu x => x ∈ K ∧ eps ≤ dist (V nu x) (L x))
      (fun _ b hb => h b hb)
  obtain ⟨x, _, σ, hσ, hx⟩ := hK.tendsto_subseq (fun n => (hbad n).1)
  have hleft := hmoving x (xn ∘ σ) (nu ∘ σ) hx (hanti.comp_monotone hσ.monotone)
    (hzero.comp hσ.tendsto_atTop)
  have hright := hL.continuousAt.tendsto.comp hx
  have hdist := hleft.dist hright
  rw [dist_self] at hdist
  obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds heps)).exists
  exact (not_lt_of_ge (hbad (σ n)).2) hn

private theorem markov_moving_nat {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hmoving : selectedFromMovingStarts hd hg j L)
    (x : Vec d) (xn : ℕ → Vec d) (nu : ℕ → Ioi (0 : ℝ))
    (hx : Tendsto xn atTop (𝓝 x)) (hanti : Antitone (fun n => (nu n).1))
    (hzero : Tendsto (fun n => (nu n).1) atTop (𝓝 0)) :
    Tendsto (fun n => Viscous.livePathLawFor hd hg j (nu n) (xn n)) atTop (𝓝 (L x)) := by
  have hpred : Tendsto (fun n : ℕ+ => n.val - 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab => Nat.sub_le_sub_right hab 1)
      (fun a => ⟨a.succPNat, by simp⟩)
  have h := hmoving x (fun n => xn (n.val - 1)) (fun n => nu (n.val - 1))
    (hx.comp hpred) (fun _ _ hnm => hanti (Nat.sub_le_sub_right hnm 1))
    (hzero.comp hpred)
  have hs : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab => Nat.succ_le_succ hab)
      (fun a => ⟨a.val, Nat.le_succ a.val⟩)
  simpa only [Function.comp_def, Nat.succPNat_coe, Nat.succ_sub_one] using h.comp hs

/-- Continuity of the selected family follows from diagonalization at moving starts. -/
theorem continuous_selected_of_moving {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hfixed : isSelectedPathLaw hd hg j L) (hmoving : selectedFromMovingStarts hd hg j L) :
    Continuous L := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  apply e.isEmbedding.continuous_iff.mpr
  exact markov_continuous_of_moving (fun nu x => e (Viscous.livePathLawFor hd hg j nu x))
    (e ∘ L) (fun x => (e.continuous.tendsto _).comp (hfixed x))
    (fun x xn nu hx hanti hzero => (e.continuous.tendsto _).comp
      (markov_moving_nat hd hg hmoving x xn nu hx hanti hzero))

/-- The selected laws converge locally uniformly in the Lévy–Prokhorov distance. -/
theorem compactUniform_selected_of_moving {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hfixed : isSelectedPathLaw hd hg j L) (hmoving : selectedFromMovingStarts hd hg j L) :
    selectedCompactUniform hd hg j L := by
  unfold selectedCompactUniform
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  exact markov_compact_uniform_of_moving (fun nu x => e (Viscous.livePathLawFor hd hg j nu x))
    (e ∘ L) (e.continuous.comp (continuous_selected_of_moving hd hg hfixed hmoving))
    (fun x xn nu hx hanti hzero => (e.continuous.tendsto _).comp
      (markov_moving_nat hd hg hmoving x xn nu hx hanti hzero))

/-- Expectations of bounded continuous path tests converge locally uniformly in the start. -/
theorem limitUniformPathTest {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hfixed : isSelectedPathLaw hd hg j L) (hmoving : selectedFromMovingStarts hd hg j L)
    (F : ContinuousPath (Vec d) →ᵇ ℝ) (K : Set (Vec d)) (hK : IsCompact K)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ nu : Ioi (0 : ℝ), nu.1 < delta → ∀ x ∈ K,
      |(∫ w, F w ∂(Viscous.livePathLawFor hd hg j nu x).toMeasure) -
        ∫ w, F w ∂(L x).toMeasure| < eps := by
  let E (μ : PathLaw d) := ∫ w, F w ∂μ.toMeasure
  have hE : Continuous E := ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
  exact markov_compact_uniform_of_moving (fun nu x => E (Viscous.livePathLawFor hd hg j nu x))
    (E ∘ L) (hE.comp (continuous_selected_of_moving hd hg hfixed hmoving))
    (fun x xn nu hx hanti hzero => (hE.tendsto _).comp
      (markov_moving_nat hd hg hmoving x xn nu hx hanti hzero)) K hK eps heps

/-- The selected law at every start is concentrated on paths with that initial point. -/
theorem selectedPathLaw_starts {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hfixed : isSelectedPathLaw hd hg j L) (x : Vec d) :
    (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 := by
  let nu (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hnu : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (nu n).2⟩)
  let A := {w : ContinuousPath (Vec d) | w 0 = x}
  have hA : IsClosed A :=
    isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const
  have hmass (n : ℕ) : (Viscous.livePathLawFor hd hg j (nu n) x).toMeasure A = 1 := by
    obtain ⟨_, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg j (nu n)).1
    exact hK.2.2.1 x
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ((hfixed x).comp hnu) hA
  change (limsup (fun n => (Viscous.livePathLawFor hd hg j (nu n) x).toMeasure A) atTop) ≤
    (L x).toMeasure A at h
  simp only [hmass, limsup_const] at h
  exact le_antisymm prob_le_one h

end SpontaneousStochasticity.Markov
