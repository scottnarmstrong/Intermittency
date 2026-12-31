module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Variance.Main.Child
import QuenchedIntermittency.Ext.Upd.Annulus.ColourChernoff
import ScalarMultifractal.Thin.Block.Geometry
import ScalarMultifractal.Thin.Block.Selection

/-! # The number of cells of a block on which local events occur (Lemma 9.7)

Source: `sections/09-thin.tex:87-91`. The cells of scale `s` are coloured by their position in the cells
of scale `s + d + 2`. The windows `W_Q` of two cells of one colour are at distance at least
`√d 3^{s+2}`, so events of the shells of the scales at most `s + 2` on these windows are independent.
All colours have the same number of cells, and the exponential Markov inequality applies to each. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions.ShellField (norm_vec_le_vecNorm)
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- **Finite range**: events of the shells of the scales at most `l` on separated sets. -/
private theorem measure_biInter_of_separated (M : ABKModel d) (hrange : PointRangeDependence M)
    (l : ℤ) {α : Type*} {V : α → Set (Vec d)} (hV : ∀ i, MeasurableSet (V i)) (S : Finset α)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ y ∈ V i, ∀ y' ∈ V j,
      √d * (3 : ℝ) ^ l ≤ vecNorm (y - y'))
    {A : α → Set (ℤ → ShellField d)} (hA : ∀ i ∈ S, MeasurableSet[sigmaLE M l (V i)] (A i)) :
    M.P.toMeasure (⋂ i ∈ S, A i) = ∏ i ∈ S, M.P.toMeasure (A i) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih =>
    have hsub (j : α) (hj : j ∈ S) : j ∈ Finset.cons i S hi := Finset.mem_cons_of_mem hj
    have hS : MeasurableSet[sigmaLE M l (⋃ j ∈ S, V j)] (⋂ j ∈ S, A j) := by
      let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l (⋃ j ∈ S, V j)
      exact Finset.measurableSet_biInter _ fun j hj ↦
        Weighted.wtSigmaLE_mono M le_rfl (Set.subset_biUnion_of_mem (u := V) hj) _ (hA j (hsub j hj))
    have hind := indep_sigmaLE M hrange l (hV i)
      (Finset.measurableSet_biUnion S fun j _ ↦ hV j) fun y hy y' hy' ↦ by
        obtain ⟨j, hj, hy'⟩ := Set.mem_iUnion₂.1 hy'
        exact hdist i (Finset.mem_cons_self _ _) j (hsub j hj) (fun h ↦ hi (h ▸ hj)) y hy y' hy'
    have h := (Indep_iff _ _ _).1 hind _ _ (hA i (Finset.mem_cons_self _ _)) hS
    rw [Finset.prod_cons, ← ih (fun a ha b hb ↦ hdist a (hsub a ha) b (hsub b hb))
      (fun j hj ↦ hA j (hsub j hj)), ← h]
    congr 1
    ext ω
    simp

/-- The exponential moment of an indicator. -/
private theorem mgf_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {p : ℝ} (hp : 0 ≤ p)
    (h : P A ≤ ENNReal.ofReal p) :
    Integrable (fun ω ↦ Real.exp (1 * A.indicator (fun _ ↦ (1 : ℝ)) ω)) P ∧
      mgf (A.indicator fun _ ↦ (1 : ℝ)) P 1 ≤ Real.exp ((Real.exp 1 - 1) * p) := by
  have he : (fun ω ↦ Real.exp (1 * A.indicator (fun _ ↦ (1 : ℝ)) ω)) =
      fun ω ↦ 1 + A.indicator (fun _ ↦ Real.exp 1 - 1) ω := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hi : Integrable (A.indicator fun _ ↦ Real.exp 1 - 1) P := (integrable_const _).indicator hA
  have he1 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
  refine ⟨he ▸ (integrable_const 1).add hi, ?_⟩
  rw [mgf, he, integral_add (integrable_const 1) hi, integral_const, integral_indicator_const _ hA,
    probReal_univ, one_smul, smul_eq_mul]
  have hr : P.real A ≤ p := ENNReal.toReal_le_of_le_ofReal hp h
  have h₁ := mul_le_mul_of_nonneg_right hr he1
  have h₂ := Real.add_one_le_exp ((Real.exp 1 - 1) * p)
  linarith only [h₁, h₂]

open Classical in
/-- The exponential Markov inequality for events with the product rule. -/
private theorem measure_card_gt_le_exp {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Finset α) (hS : S.Nonempty) {A : α → Set Ω}
    (hA : ∀ i ∈ S, NullMeasurableSet (A i) P)
    (hprod : ∀ T ⊆ S, P (⋂ i ∈ T, A i) = ∏ i ∈ T, P (A i)) {p β : ℝ} (hp : 0 ≤ p) (hpβ : 4 * p ≤ β)
    (h : ∀ i ∈ S, P (A i) ≤ ENNReal.ofReal p) :
    P {ω | β * S.card < ((S.filter fun i ↦ ω ∈ A i).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(β * S.card / 2))) := by
  have hex (i : α) : ∃ A', MeasurableSet A' ∧ (i ∈ S → A i =ᵐ[P] A') := by
    by_cases hi : i ∈ S
    · obtain ⟨A', -, h₁, h₂⟩ := (hA i hi).exists_measurable_superset_ae_eq
      exact ⟨A', h₁, fun _ ↦ h₂.symm⟩
    · exact ⟨∅, MeasurableSet.empty, fun h ↦ absurd h hi⟩
  choose A' hA' hAA' using hex
  have hle (i : α) (hi : i ∈ S) : P (A' i) ≤ ENNReal.ofReal p :=
    (measure_congr (hAA' i hi)).symm.trans_le (h i hi)
  have hind : iIndepSet (fun i : S ↦ A' i) P := by
    rw [iIndepSet_iff_meas_biInter fun i : S ↦ hA' i]
    intro T
    have h₁ := hprod (T.map (Function.Embedding.subtype _)) fun i hi ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact j.2
    rw [Finset.prod_map] at h₁
    have h₂ : (⋂ i ∈ T.map (Function.Embedding.subtype _), A i) =ᵐ[P] ⋂ i ∈ T, A' i := by
      have : (⋂ i ∈ T.map (Function.Embedding.subtype _), A i) = ⋂ i ∈ T, A (i : α) := by
        ext ω; simp
      rw [this]
      exact Finset.eventuallyEqSet_iInter T fun i _ ↦ hAA' i i.2
    rw [← measure_congr h₂, h₁]
    exact Finset.prod_congr rfl fun i _ ↦ measure_congr (hAA' i i.2)
  have hind' (b : Unit) : iIndepFun (fun (i : ↥(S.filter (fun _ ↦ () = b))) ↦
      (A' i).indicator fun _ ↦ (1 : ℝ)) P :=
    (hind.iIndepFun_indicator (β := ℝ)).precomp
      (g := fun i : ↥(S.filter (fun _ ↦ () = b)) ↦ (⟨i.1, (Finset.mem_filter.1 i.2).1⟩ : S))
      fun i j hij ↦ Subtype.ext (Subtype.mk.inj hij)
  have he := Real.exp_one_lt_three
  have key := QuenchedIntermittency.coloured_average_tail P S hS (fun _ ↦ ())
    (fun i ↦ (A' i).indicator fun _ ↦ (1 : ℝ)) (fun i ↦ measurable_const.indicator (hA' i)) hind'
    one_pos (a := (Real.exp 1 - 1) * p)
    (mul_nonneg (sub_nonneg.2 (Real.one_le_exp zero_le_one)) hp)
    (fun i hi ↦ (mgf_indicator_le (hA' i) hp (hle i hi)).1)
    (fun i hi ↦ (mgf_indicator_le (hA' i) hp (hle i hi)).2) (t := β) (by
      rw [Fintype.card_unit, Nat.cast_one, mul_one, div_one]
      have := mul_le_mul_of_nonneg_right he.le hp
      linarith only [this, hpβ])
  rw [Fintype.card_unit, Nat.cast_one, one_mul, one_mul, mul_one] at key
  refine le_trans (measure_mono_ae ?_) key
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ S, (ω ∈ A i ↔ ω ∈ A' i) :=
    (Finset.eventually_all S).2 fun i hi ↦ (hAA' i hi).mem_iff
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  filter_upwards [hall] with ω hω h₁
  change β * S.card < _ at h₁
  rw [inv_mul_eq_div, lt_div_iff₀ hc]
  refine h₁.trans_eq ?_
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Set.indicator_apply, hω i hi]

/-- Two windows of cells of one colour are separated. -/
private theorem window_separated {s : ℤ} (x : Vec d) {c c' a : Fin d → ℤ} (hc : c ≠ c')
    {y y' : Vec d}
    (hy : y ∈ closure (cube (x + latticePt s (crvar2Fine s (s + (d + 2 : ℕ)) c a)) (s + 2)))
    (hy' : y' ∈ closure (cube (x + latticePt s (crvar2Fine s (s + (d + 2 : ℕ)) c' a)) (s + 2))) :
    √d * (3 : ℝ) ^ (s + 2) ≤ vecNorm (y - y') := by
  have hcl {z w : Vec d} (h : w ∈ closure (cube z (s + 2))) : ‖w - z‖ ≤ (3 : ℝ) ^ (s + 2) / 2 := by
    have := closure_minimal (s := cube z (s + 2)) (t := Metric.closedBall z ((3 : ℝ) ^ (s + 2) / 2))
      (fun w hw ↦ mem_closedBall_iff_norm.2 (mem_cube_iff_norm_sub_lt.1 hw).le)
      Metric.isClosed_closedBall h
    exact mem_closedBall_iff_norm.1 this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have h₁ := (norm_le_pi_norm _ i).trans (hcl hy)
  have h₂ := (norm_le_pi_norm _ i).trans (hcl hy')
  have h₃ := (norm_le_pi_norm _ i).trans (norm_vec_le_vecNorm (y - y'))
  rw [crvar2_latticePt_fine _ _ _ _ (by omega : s ≤ s + (d + 2 : ℕ))] at h₁ h₂
  simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] at h₁ h₂ h₃
  have hs : (0 : ℝ) < 3 ^ (s + 2) := by positivity
  have h₄ : (3 : ℝ) ^ (s + (d + 2 : ℕ)) ≤
      |latticePt (s + (d + 2 : ℕ)) c i - latticePt (s + (d + 2 : ℕ)) c' i| := by
    have h : latticePt (s + (d + 2 : ℕ)) c i - latticePt (s + (d + 2 : ℕ)) c' i =
        (3 : ℝ) ^ (s + (d + 2 : ℕ)) * ((c i - c' i : ℤ) : ℝ) := by
      simp only [latticePt, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [h, abs_mul, abs_of_pos (by positivity)]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  have h₅ : (√d + 1) * (3 : ℝ) ^ (s + 2) ≤ (3 : ℝ) ^ (s + (d + 2 : ℕ)) := by
    have : (3 : ℝ) ^ (s + (d + 2 : ℕ)) = 3 ^ d * 3 ^ (s + 2) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    have hd : √(d : ℝ) ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Real.sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast hd))
    have h3 : ((d + 1 : ℕ) : ℝ) ≤ ((3 ^ d : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.lt_pow_self (by norm_num))
    push_cast at h3
    linarith only [hd, h3]
  refine le_trans ?_ h₃
  rw [abs_le] at h₁ h₂
  rcases abs_cases (latticePt (s + (d + 2 : ℕ)) c i - latticePt (s + (d + 2 : ℕ)) c' i) with
    ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h₄
  · exact le_trans (by linarith only [h₁.1, h₂.2, h₄, h₅]) (le_abs_self _)
  · exact le_trans (by linarith only [h₁.2, h₂.1, h₄, h₅]) (neg_le_abs _)

open Classical in
/-- **The number of cells with a rare local event.** Let `A y` be events of the shells of the scales
at most `s + 2` on the closures of the windows `W_Q` of the cells `Q` of scale `s` of `x + □_r`, of
probability at most `p ≤ β/4`. Then more than `βn` of the `n` events occur with probability at most
`3^{d(d+2)} exp(-β 3^{d(r-s-d-2)}/2)`. -/
theorem measure_card_local_gt_le (M : ABKModel d) {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    (x : Vec d) {s r : ℤ} (hs : s + (d + 2 : ℕ) ≤ r) {A : (Fin d → ℤ) → Set (ℤ → ShellField d)}
    (hA : ∀ y ∈ cellFin d s r,
      MeasurableSet[sigmaLE M (s + 2) (closure (cube (x + latticePt s y) (s + 2)))] (A y))
    {p β : ℝ} (hp : 0 ≤ p) (hpβ : 4 * p ≤ β)
    (h : ∀ y ∈ cellFin d s r, M.P.toMeasure (A y) ≤ ENNReal.ofReal p) :
    M.P.toMeasure {ω | β * (cellFin d s r).card <
        (((cellFin d s r).filter fun y ↦ ω ∈ A y).card : ℝ)} ≤
      ENNReal.ofReal ((cellFin d s (s + (d + 2 : ℕ))).card *
        Real.exp (-(β * (cellFin d (s + (d + 2 : ℕ)) r).card / 2))) := by
  set k : ℤ := s + (d + 2 : ℕ) with hk
  have hsk : s ≤ k := by omega
  have hfm {a c : Fin d → ℤ} (ha : a ∈ cellFin d s k) (hc : c ∈ cellFin d k r) :
      crvar2Fine s k c a ∈ cellFin d s r :=
    mem_cellFin.2 (fine_mem hsk hs (mem_cellFin.1 hc) (mem_cellFin.1 ha))
  have hone (a : Fin d → ℤ) (ha : a ∈ cellFin d s k) :
      M.P.toMeasure {ω | β * (cellFin d k r).card <
        (((cellFin d k r).filter fun c ↦ ω ∈ A (crvar2Fine s k c a)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(β * (cellFin d k r).card / 2))) := by
    refine measure_card_gt_le_exp (cellFin d k r) (Finset.card_pos.1 (card_cellFin_pos d hs))
      (fun c hc ↦ nullMeasurableSet_of_sigmaLE M (hA _ (hfm ha hc))) (fun T hT ↦ ?_) hp hpβ
      fun c hc ↦ h _ (hfm ha hc)
    exact measure_biInter_of_separated M hM.2.2 (s + 2)
      (V := fun c ↦ closure (cube (x + latticePt s (crvar2Fine s k c a)) (s + 2)))
      (fun _ ↦ isClosed_closure.measurableSet) T
      (fun c _ c' _ hcc y hy y' hy' ↦ window_separated x hcc hy hy') fun c hc ↦ hA _ (hfm ha (hT hc))
  have hcard : ((cellFin d k r).card : ℝ) * (cellFin d s k).card = (cellFin d s r).card := by
    exact_mod_cast card_cells_mul d hsk hs
  refine (measure_mono (t := ⋃ a ∈ cellFin d s k, {ω | β * (cellFin d k r).card <
      (((cellFin d k r).filter fun c ↦ ω ∈ A (crvar2Fine s k c a)).card : ℝ)}) fun ω hω ↦ ?_).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans_eq ?_))
  · change β * (cellFin d s r).card < _ at hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and, not_lt] at hcon
    refine not_lt.2 ?_ hω
    have hsub : (cellFin d s r).filter (fun y ↦ ω ∈ A y) ⊆ (cellFin d s k).biUnion fun a ↦
        ((cellFin d k r).filter fun c ↦ ω ∈ A (crvar2Fine s k c a)).image
          fun c ↦ crvar2Fine s k c a := by
      intro y hy
      obtain ⟨hy, hyA⟩ := Finset.mem_filter.1 hy
      obtain ⟨c, hc, a, ha, rfl⟩ := exists_fine hsk hs (mem_cellFin.1 hy)
      exact Finset.mem_biUnion.2 ⟨a, mem_cellFin.2 ha, Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨mem_cellFin.2 hc, hyA⟩, rfl⟩⟩
    calc (((cellFin d s r).filter fun y ↦ ω ∈ A y).card : ℝ) ≤ ∑ a ∈ cellFin d s k,
          (((cellFin d k r).filter fun c ↦ ω ∈ A (crvar2Fine s k c a)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun a _ ↦ Finset.card_image_le))
      _ ≤ ∑ _a ∈ cellFin d s k, β * (cellFin d k r).card := Finset.sum_le_sum hcon
      _ = β * (cellFin d s r).card := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hcard]; ring
  · rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]

end ScalarMultifractal.Thin.Block
