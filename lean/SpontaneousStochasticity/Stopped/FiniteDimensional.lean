module

public import SpontaneousStochasticity.Stopped.Weighted
import SpontaneousStochasticity.Stopped.Exhaustion
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Backward iteration of killed transitions and cube exhaustion -/

public section

namespace SpontaneousStochasticity.Stopped

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Filter
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Killedgraph
open Interfaces.Occupation Interfaces.Oplimit Interfaces.Pathmod
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

private theorem stopped_at_zero_survives {Q : Set (Vec d)} (hQ : IsOpen Q)
    {w : ContinuousPath (Vec d)} (h0 : w 0 ∈ Q) :
    (↑(0 : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime Q w := by
  apply lt_of_not_ge
  intro h
  obtain ⟨r, hr⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy Q hQ 0 w).mp h
  have he : (r : ℝ≥0) = 0 := le_antisymm r.2 zero_le
  exact hr (he.symm ▸ h0)

private theorem measurable_stopped_prod (I : Finset ℝ≥0) (f : ℝ≥0 → Vec d → ℝ)
    (hf : ∀ i, Measurable (f i)) (s : ℝ≥0)
    (hI : ∀ i ∈ I, i ≤ s) :
    Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) s]
      (fun w : ContinuousPath (Vec d) => ∏ i ∈ I, f i (w i)) := by
  apply Finset.measurable_prod
  intro i hi
  exact (hf i).comp
    ((ContinuousPath.measurable_coordinateProcess_canonicalFiltration i).mono
      (ContinuousPath.canonicalFiltration.mono (hI i hi)) le_rfl)

private theorem norm_stopped_prod_le (I : Finset ℝ≥0) (f : ℝ≥0 → Vec d → ℝ)
    (b : ℝ≥0 → ℝ) (hfb : ∀ i y, ‖f i y‖ ≤ b i) (w : ContinuousPath (Vec d)) :
    ‖∏ i ∈ I, f i (w i)‖ ≤ ∏ i ∈ I, b i := by
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hfb i _)

/-- Backward iteration identifies the killed finite-dimensional expectations, and cube
exhaustion identifies the full coordinate products. The inputs are e.killed.identification,
`e.limit.markov` (future law), `l.killed.graph` (exit measurable) and `l.killed.graph` (semigroup). -/
theorem stopped_finite_dimensional_cond (h_killed : killedIdentificationStmt)
    (h_future : limitMarkovFutureLawStmt) (h_exit : killedGraphExitMeasurableStmt)
    (h_semigroup : killedGraphSemigroupStmt)
    [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)}
    (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
    (hAcc : isClosedCubeEvent hd hg P Acc) (hStarAcc : Astar ⊆ Acc)
    (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d) (hsign : SignInvariant Astar)
    (hsel : selectedOnEvent hd hg hA L)
    (huni : ∀ j : Astar, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : Astar) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (reverse : Bool)
    (x : Vec d) (law : PathLaw d)
    (hstart : law.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) :
    let signed : Astar :=
      if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    (∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
      ∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)),
        isZeroKilledResolvent hd hg ⟨signed.1, hA signed.2⟩ 0 (pow_pos zero_lt_three M.val)
          ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩) u →
        Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑f, f.continuous⟩)
          ContinuousPath.canonicalFiltration law.toMeasure) →
    ∀ (I : Finset ℝ≥0) (f : ℝ≥0 → Vec d → ℝ),
      (∀ i, Measurable (f i)) → (∀ i, ∃ b : ℝ, ∀ y, ‖f i y‖ ≤ b) →
      (∫ w, ∏ i ∈ I, f i (w i) ∂law.toMeasure) =
        ∫ w, ∏ i ∈ I, f i (w i) ∂(L signed x).toMeasure := by
  classical
  intro signed hTests I f hfm hfb
  choose b hb using hfb
  have hb0 (i : ℝ≥0) : 0 ≤ b i := (norm_nonneg (f i 0)).trans (hb i 0)
  let selected := L signed x
  let Tests (M : ℕ+) (ρ : PathLaw d) :=
    ∀ (lam : ℝ) (hlam : 0 < lam) (g : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)),
      isZeroKilledResolvent hd hg ⟨signed.1, hA signed.2⟩ 0 (pow_pos zero_lt_three M.val)
        ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑g, g.continuous⟩) u →
      Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑g, g.continuous⟩)
        ContinuousPath.canonicalFiltration ρ.toMeasure
  have hselTests (M : ℕ+) : Tests M selected := fun _ hlam g u hu =>
    stopped_existence_cond h_killed h_future h_exit hd hg hA L hsel huni signed x M hlam g u hu
  have hstartSel : selected.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 :=
    stopped_selected_starts hd hg (hsel signed) x
  have hTrans (M : ℕ+) (ρ : PathLaw d) (hρ : Tests M ρ) :=
    stopped_transition_cond h_killed h_exit h_semigroup hd hg cells Acc Aop Astar Adiss hAcc
      hStarAcc hA L hsign hsel huni j hj reverse M ρ hρ
  have hK (M : ℕ+) (s : ℝ≥0) {g : Vec d → ℝ} (hg' : Measurable g)
      (hb : ∃ c : ℝ, ∀ y, ‖g y‖ ≤ c) :
      Measurable (fun y => ∫ v, stoppedObservation (triadicCube d M) g s v ∂(L signed y).toMeasure) :=
    measurable_stopped_mean_cond h_semigroup hd hg cells Aop Astar Adiss hA L hsign hsel huni j hj
      reverse M s g hg' hb
  have hkilled (M : ℕ+) (hx : x ∈ (triadicCube d M : Set (Vec d))) (J : Finset ℝ≥0) :
      ∀ s : ℝ≥0, (∀ i ∈ J, i ≤ s) → ∀ g : Vec d → ℝ, Measurable g →
        (∃ c : ℝ, ∀ y, ‖g y‖ ≤ c) →
        (∫ w, (∏ i ∈ J, f i (w i)) * stoppedObservation (triadicCube d M) g s w ∂law.toMeasure) =
          ∫ w, (∏ i ∈ J, f i (w i)) * stoppedObservation (triadicCube d M) g s w ∂selected.toMeasure := by
    let Q := triadicCube d M
    induction J using Finset.induction_on_max with
    | empty =>
      intro s _ g hgm hgb
      simp only [Finset.prod_empty, one_mul]
      have hbase (ρ : PathLaw d) (hρ : Tests M ρ)
          (h0 : ρ.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) :
          (∫ w, stoppedObservation Q g s w ∂ρ.toMeasure) =
            ∫ v, stoppedObservation Q g s v ∂selected.toMeasure := by
        have htest := hTrans M ρ hρ 0 s (fun _ => 1) measurable_const
          ⟨1, fun _ => norm_one.le⟩ g hgm hgb
        simp only [zero_add, one_mul] at htest
        refine htest.trans (integral_eq_const ?_)
        have h0m : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
          (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
        filter_upwards [(mem_ae_iff_prob_eq_one h0m).mpr h0] with w hw
        have hs := stopped_at_zero_survives Q.isOpen (show w 0 ∈ (Q : Set _) from hw.symm ▸ hx)
        change (if (↑(0 : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w then
            ∫ v, stoppedObservation Q g s v ∂(L signed (w 0)).toMeasure else 0) = _
        rw [ite_eq_left hs, hw]
      exact (hbase law (hTests M hx) hstart).trans (hbase selected (hselTests M) hstartSel).symm
    | insert a J ha ih =>
      intro s hJ g hgm ⟨c, hc⟩
      have haJ : a ∉ J := fun h => (ha a h).false
      have has : a ≤ s := hJ a (Finset.mem_insert_self _ _)
      let K (y : Vec d) := ∫ v, stoppedObservation Q g (s - a) v ∂(L signed y).toMeasure
      let g' (y : Vec d) := f a y * K y
      let Z (w : ContinuousPath (Vec d)) := ∏ i ∈ insert a J, f i (w i)
      have hZ : Measurable[ContinuousPath.canonicalFiltration a] Z :=
        measurable_stopped_prod _ f hfm a fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact (ha i hi).le
      have hK' : Measurable K := hK M (s - a) hgm ⟨c, hc⟩
      have hg'm : Measurable g' := (hfm a).mul hK'
      have hc0 := (norm_nonneg (g 0)).trans (hc 0)
      have hg'b (y : Vec d) : ‖g' y‖ ≤ b a * c := by
        rw [show g' y = f a y * K y from rfl, norm_mul]
        exact mul_le_mul (hb a y)
          (norm_stopped_mean_le (L signed) Q (s - a) g hc0 hc y) (norm_nonneg _) (hb0 a)
      have hstep (ρ : PathLaw d) (hρ : Tests M ρ) :
          (∫ w, Z w * stoppedObservation Q g s w ∂ρ.toMeasure) =
            ∫ w, (∏ i ∈ J, f i (w i)) * stoppedObservation Q g' a w ∂ρ.toMeasure := by
        have ht := hTrans M ρ hρ a (s - a) Z hZ
          ⟨_, norm_stopped_prod_le _ f b hb⟩ g hgm ⟨c, hc⟩
        rw [add_tsub_cancel_of_le has] at ht
        refine ht.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
        by_cases hw : (a : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
        · simp only [stoppedObservation, show (triadicCube d M : Set (Vec d)) = Q from rfl,
            ite_eq_left hw, Z, Finset.prod_insert haJ, g', K]
          ring
        · simp only [stoppedObservation, show (triadicCube d M : Set (Vec d)) = Q from rfl,
            ite_eq_right hw, mul_zero]
      exact (hstep law (hTests M hx)).trans ((ih a (fun i hi => (ha i hi).le) g' hg'm ⟨_, hg'b⟩).trans
        (hstep selected (hselTests M)).symm)
  let s := I.sup id
  let G (w : ContinuousPath (Vec d)) := ∏ i ∈ I, f i (w i)
  have hI : ∀ i ∈ I, i ≤ s := fun i hi => Finset.le_sup (f := id) hi
  have hG : Measurable G := (measurable_stopped_prod I f hfm s hI).mono
    (ContinuousPath.canonicalFiltration.le s) le_rfl
  have hGb : 0 ≤ ∏ i ∈ I, b i := Finset.prod_nonneg fun i _ => hb0 i
  have hlim (ρ : PathLaw d) := stopped_integral_tendsto_unrestricted ρ s hG hGb
    (norm_stopped_prod_le I f b hb)
  have hEq : ∀ᶠ n : ℕ in atTop,
      (∫ w in {w | (s : ℝ≥0∞) < ContinuousPath.exitTime
        (triadicCube d n.succPNat : Set _) w}, G w ∂law.toMeasure) =
      ∫ w in {w | (s : ℝ≥0∞) < ContinuousPath.exitTime
        (triadicCube d n.succPNat : Set _) w}, G w ∂selected.toMeasure := by
    filter_upwards [stopped_eventually_start_mem x] with n hn
    let Q := triadicCube d n.succPNat
    let S := {w : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
    have hS : MeasurableSet S := ContinuousPath.measurableSet_lt_exitTime (Q : Set (Vec d)) Q.isOpen s
    have heq (w : ContinuousPath (Vec d)) :
        G w * stoppedObservation Q (fun _ => 1) s w = S.indicator G w := by
      by_cases hw : (s : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
      · rw [indicator_of_mem (show w ∈ S from hw), stoppedObservation, ite_eq_left hw, mul_one]
      · rw [indicator_of_notMem (show w ∉ S from hw), stoppedObservation, ite_eq_right hw, mul_zero]
    have h := hkilled n.succPNat hn I s hI (fun _ => 1) measurable_const ⟨1, fun _ => norm_one.le⟩
    change (∫ w, G w * stoppedObservation Q (fun _ => 1) s w ∂law.toMeasure) =
      ∫ w, G w * stoppedObservation Q (fun _ => 1) s w ∂selected.toMeasure at h
    simpa only [heq, integral_indicator hS] using h
  exact tendsto_nhds_unique (hlim law) ((hlim selected).congr' (Filter.EventuallyEq.symm hEq))

end

end SpontaneousStochasticity.Stopped
