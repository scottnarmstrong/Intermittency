module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.GoodCopy
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Likelihood
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.BlockSize

/-! # The probability of the good event for the sample and its copy, for the blocks

Section 11, Step 6g, (e.ord6.prob) (`12-order.tex:381–385`), centred at `0`. The blocks of Step 6b are those above the
scale `i_* = l + j_d + 4`: their number is `maxCount` for `N_t = -i_*`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted QuenchedIntermittency.Separation
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

/-- The blocks above the scale `l + j_d + 4` (`12-order.tex:280–284`). -/
@[expose] def copyBlocks (act outer inner hom spacer : ℤ) (jd : ℕ) (l : ℤ) : BlockScales :=
  ⟨act, outer, inner, hom, spacer, BlockScales.maxCount act outer spacer (-(l + jd + 4))⟩

section Scales

variable {act outer inner hom spacer l : ℤ} {jd r : ℕ}

private theorem copyBlocks_scales (ha : 1 ≤ act) (ho : 1 ≤ outer) (hi : 1 ≤ inner) (hh : 1 ≤ hom)
    (hs : outer + inner + hom + (r + 5) ≤ spacer + 1) (hact : 3 * (act + spacer) ≤ 4 * act)
    (hl : l + jd + 7 + outer ≤ 0) :
    let G := copyBlocks act outer inner hom spacer jd l
    (∀ j : ℤ, 1 ≤ j → l + jd + 4 ≤ G.cutoff j) ∧ (∀ k ∈ G.active, l < k) ∧
      l + jd + 4 ≤ G.outerScale 0 + 2 ∧ (G.count : ℝ) ≤ -(l : ℝ) / 2 ∧
      3 / 4 * (-(l : ℝ) - (jd + 7 + outer + (act + spacer))) ≤ G.active.card := by
  intro G
  have hP : 0 < G.period := show 0 < act + spacer by lia
  have hN : G.outer + 3 ≤ -(l + jd + 4) := show outer + 3 ≤ _ by lia
  have h0 := (G.outerScale_zero_mem hP hN rfl).1
  have h0' : l + jd + 4 + outer ≤ G.outerScale 0 := by
    have : outer ≤ G.outerScale 0 + -(l + jd + 4) := h0
    lia
  have hcut (j : ℤ) (hj : 1 ≤ j) : l + jd + 4 ≤ G.cutoff j := by
    have h1 := (G.scales_lt ho hi hh ha (show outer + inner + hom + 2 ≤ spacer by lia) j).1
    have h2 := G.outerScale_mono hP.le (show 0 ≤ j - 1 by lia)
    lia
  refine ⟨hcut, fun k hk ↦ ?_, by lia, ?_, ?_⟩
  · obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.1 hk
    have h1 := hcut j (Finset.mem_Icc.1 hj).1
    obtain ⟨-, h2, h3, -⟩ := G.scales_lt ho hi hh ha (show outer + inner + hom + 2 ≤ spacer by lia) j
    have h4 := (Finset.mem_Icc.1 hk).1
    lia
  · have h1 : (G.count : ℤ) * (act + spacer) ≤ -(l + jd + 4) :=
      G.count_mul_period_le hP (show 0 ≤ outer by lia) hN rfl
    have h2 : (G.count : ℤ) * 2 ≤ G.count * (act + spacer) :=
      mul_le_mul_of_nonneg_left (by lia) (Int.natCast_nonneg _)
    have h3 : (G.count : ℤ) * 2 ≤ -l := by lia
    have h4 : (G.count : ℝ) * 2 ≤ -(l : ℝ) := by exact_mod_cast h3
    linarith only [h4]
  · have h1 := G.le_card_active (show 0 ≤ act by lia) (show 0 ≤ spacer by lia) hP hN rfl
    have hP' : (0 : ℝ) < act + spacer := by exact_mod_cast hP
    have h2 : (3 / 4 : ℝ) ≤ act / (act + spacer) := by
      rw [div_le_div_iff₀ (by norm_num) hP']
      have : 3 * ((act : ℝ) + spacer) ≤ 4 * act := by exact_mod_cast hact
      linarith only [this]
    have e1 : (G.act : ℝ) / G.period = act / (act + spacer) := by
      change (act : ℝ) / ((act + spacer : ℤ) : ℝ) = _
      push_cast
      rfl
    have e2 : ((-(l + jd + 4) : ℤ) : ℝ) - G.outer - 3 - G.period =
        -(l : ℝ) - (jd + 7 + outer + (act + spacer)) := by
      change ((-(l + jd + 4) : ℤ) : ℝ) - (outer : ℝ) - 3 - ((act + spacer : ℤ) : ℝ) = _
      push_cast
      ring
    rw [e1, e2] at h1
    rcases le_or_gt 0 (-(l : ℝ) - (jd + 7 + outer + (act + spacer))) with h | h
    · exact (mul_le_mul_of_nonneg_right h2 h).trans h1
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h.le).trans (Nat.cast_nonneg _)

/-- The conditions of `exists_tilt_goodVertices` on the blocks, for small `γ`. -/
private theorem copyBlocks_conditions {d : ℕ} [NeZero d] {δ γ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {act outer inner hom spacer l : ℤ} {jd r : ℕ}
    (ha : 1 ≤ act) (ho : 1 ≤ outer) (hi : 1 ≤ inner) (hh : 1 ≤ hom)
    (hs : outer + inner + hom + (r + 5) ≤ spacer + 1)
    (hlen : Real.log (4 * d / δ) + (r + 5) ≤ outer + act + inner + hom)
    (hγ : γ ≤ 1 / (2 * ((outer + act + inner + hom - 1 : ℤ) : ℝ))) :
    let G := copyBlocks act outer inner hom spacer jd l
    let b : Fin G.count → ℤ := fun j ↦ G.cutoff ((j : ℕ) + 1)
    let c : Fin G.count → ℤ := fun j ↦ G.outerScale ((j : ℕ) + 1)
    (∀ j, b j < c j) ∧ (Pairwise fun j j' ↦ c j + r + 5 ≤ b j' ∨ c j' + r + 5 ≤ b j) ∧
      (∀ j, (3 : ℝ) ^ (γ * ((c j : ℝ) - b j)) ≤ 2) ∧
      ∀ j, Real.log (4 * d / (δ * (1 - δ) ^ ((c j - b j).toNat + r + 4))) ≤
        2 * ((c j : ℝ) - b j) := by
  intro G b c
  set len : ℤ := outer + act + inner + hom - 1 with hlen'
  have hP : 0 ≤ G.period := show 0 ≤ act + spacer by lia
  have hlen0 : 0 < (len : ℝ) := by
    have : 0 < len := by lia
    exact_mod_cast this
  have hbc (j : Fin G.count) : c j - b j = len := G.outerScale_sub_cutoff _
  have hlenR (j : Fin G.count) : (c j : ℝ) - b j = len := by exact_mod_cast hbc j
  refine ⟨fun j ↦ by have := hbc j; lia, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := G.gap_pairwise (q := r + 5) hP (show outer + inner + hom + (r + 5) ≤ spacer + 1 from hs)
    intro j j' hne
    refine (h hne).imp (fun h ↦ ?_) fun h ↦ ?_ <;> (rw [← add_assoc] at h; exact h)
  · rw [hlenR]
    have h1 : γ * len ≤ 1 / 2 := by
      calc γ * len ≤ 1 / (2 * len) * len := mul_le_mul_of_nonneg_right hγ hlen0.le
        _ = 1 / 2 := by field_simp
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  · have h1 : ((len.toNat : ℕ) : ℝ) = len := by
      have : ((len.toNat : ℕ) : ℤ) = len := Int.toNat_of_nonneg (by lia)
      exact_mod_cast this
    have h2 := log_div_blockWeight_le_two_mul (D := 4 * d)
      (by have := Nat.pos_of_ne_zero (NeZero.ne d); positivity) hδ len.toNat (r + 4) (by
        rw [h1, hlen']
        push_cast
        linarith only [hlen])
    rw [hlenR, hbc, add_assoc, ← h1]
    exact h2

/-- The choice of the constants of (e.ord6.prob). -/
private theorem final_exponent {δ c s A' B N a g h : ℝ} (hδ : 0 < δ) (hc : 8 * δ ≤ c)
    (hs : 2 * B + A' + 1 / (3 * δ) ≤ s) (ha : a ≤ 3 * δ * (s + A')) (hN : 3 / 4 * (s - B) ≤ N)
    (hg : Real.exp (-a) ≤ g) (hh : h ≤ Real.exp (-(c * N))) (hN0 : 0 ≤ s - B) :
    1 / 4 * Real.exp (-(3 * δ * (s + A'))) ≤ (1 - 1 / 50 - 72 / 100 ^ 2) * g - h := by
  have h1 : Real.exp (-(3 * δ * (s + A'))) ≤ g := (Real.exp_le_exp.2 (neg_le_neg ha)).trans hg
  have h2 : 3 * δ * (s + A') + 1 ≤ c * N := by
    have h3 : 8 * δ * (3 / 4 * (s - B)) ≤ c * N :=
      mul_le_mul hc hN (by positivity) ((by positivity : 0 ≤ 8 * δ).trans hc)
    have h4 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 3 * δ)
    rw [mul_add, mul_one_div_cancel (by positivity)] at h4
    linarith only [h3, h4]
  have h3 : h ≤ Real.exp (-(3 * δ * (s + A'))) / 2 := by
    refine hh.trans ((Real.exp_le_exp.2 (neg_le_neg h2)).trans ?_)
    rw [neg_add, Real.exp_add, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  linarith only [h1, h3, Real.exp_pos (-(3 * δ * (s + A')))]

end Scales

/-- The event that no vertex with a scale at most `m` and no vertex of a block occurs, and its relative
bound with the far errors of the copy. -/
private theorem exists_good_of_vertices {d : ℕ} [NeZero d] {κ : Type} [Countable κ] (cstar : ℝ)
    (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ} (hM : IsShellModel M γ cstar) {ε : ℝ} {L : ℤ}
    (hL : 0 ≤ L) (r : ℕ) {I : Finset ℤ} (K : ℝ) {jd : ℕ} {l : ℤ} (hI : ∀ k ∈ I, l < k)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (t : ℝ) {b c : κ → ℤ}
    (hb : ∀ j, l ≤ b j) {F : κ → Set (ℤ → ShellField d)} (hF : ∀ j, MeasurableSet (F j))
    (hFo : ∀ j, MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b c (.inr j)))] (F j))
    {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) {T : ℝ} (n m : ℤ)
    (hrel : ENNReal.ofReal (∏ v ∈ middleVertices κ d jd l, (1 - vertexWeight δ n v)) *
        shellTilt M cstar r 0 I K (⋂ v ∈ {v | ∀ i, v = .inl i → i ≤ m} \
          (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (vertexEvent M ε L T n F v)ᶜ) ≤
      shellTilt M cstar r 0 I K (⋂ v ∈ {v | ∀ i, v = .inl i → i ≤ m}, (vertexEvent M ε L T n F v)ᶜ))
    (hT : shellTilt M cstar r 0 I K (farEvent M jd l t) ≤
      ENNReal.ofReal ((1 - δ) ^ (qibN d + 9) / 50)) :
    ∃ Good : Set (ℤ → ShellField d), MeasurableSet Good ∧
      (∀ ω, ω ∈ Good ↔ Cutoff.LowerTailGood ω ∧
        (∀ i ≤ m, ω ∉ vertexEvent M ε L T n F (.inl i)) ∧ ∀ j, ω ∉ F j) ∧
      tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
        (Prod.fst ⁻¹' Good ∩ Prod.snd ⁻¹' farEvent M jd l t) ≤
          ENNReal.ofReal (1 / 50) * shellTilt M cstar r 0 I K Good := by
  set Bv := vertexEvent M ε L T n F with hBv
  have hBm (v : ℤ ⊕ κ) : MeasurableSet (Bv v) := by
    rcases v with i | j
    · exact measurableSet_lt measurable_const (measurable_tiltY M ε L i)
    · exact hF j
  have hBo (v : ℤ ⊕ κ) :
      MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b c v))] (Bv v) := by
    rcases v with i | j
    · exact measurable_tiltY_shellObs M ε hL i measurableSet_Ioi
    · exact hFo j
  let V : Set (ℤ ⊕ κ) := {v | ∀ i, v = .inl i → i ≤ m}
  let Good : Set (ℤ → ShellField d) := {ω | Cutoff.LowerTailGood ω} ∩ ⋂ v ∈ V, (Bv v)ᶜ
  have hac : shellTilt M cstar r 0 I K ≪ M.P.toMeasure := by
    unfold shellTilt; exact tilted_absolutelyContinuous _ _
  have hGoodQ : shellTilt M cstar r 0 I K Good =
      shellTilt M cstar r 0 I K (⋂ v ∈ V, (Bv v)ᶜ) := by
    refine measure_congr ?_
    filter_upwards [hac.ae_le (Cutoff.ae_lowerTailGood M)] with ω hω
    exact propext ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  refine ⟨Good, (Cutoff.measurableSet_lowerTailGoodSet d).inter
    (.biInter (Set.to_countable _) fun v _ ↦ (hBm v).compl), fun ω ↦ ⟨fun hω ↦ ⟨hω.1, fun i hi ↦ ?_,
      fun j ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, Set.mem_iInter₂.2 fun v hv ↦ ?_⟩⟩, ?_⟩
  · exact Set.mem_iInter₂.1 hω.2 (.inl i) fun i' h ↦ by cases h; exact hi
  · exact Set.mem_iInter₂.1 hω.2 (.inr j) fun i' h ↦ by cases h
  · rcases v with i | j
    · exact h2 i (hv i rfl)
    · exact h3 j
  · rw [hGoodQ]
    exact (measure_mono (Set.inter_subset_inter_left _
      (Set.preimage_mono Set.inter_subset_right))).trans
        (tiltCopyLaw_good_inter_farEvent_le cstar hcstar M hM r K hI hjd t hb hBo hδ n V hrel hT)

private theorem forall_Icc_of_fin {N : ℕ} {p : ℤ → Prop} (h : ∀ j : Fin N, p ((j : ℕ) + 1)) :
    ∀ j ∈ Finset.Icc (1 : ℤ) N, p j := by
  intro j hj
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) + 1 := ⟨(j - 1).toNat, by lia⟩
  exact h ⟨j', by lia⟩

private theorem scale_facts {l outer D : ℤ} {jd : ℕ} (hl : l + jd + 7 + outer ≤ 0) (ho : 1 ≤ outer)
    (hD : 0 ≤ D) : l ≤ l + jd + 4 ∧ l + jd + 4 ≤ 1 + D ∧ ∀ i, i ≤ 0 + D → i ≤ 1 + D :=
  ⟨by lia, by lia, fun i hi ↦ by lia⟩

private theorem one_le_natCast_add_one (j : ℕ) : (1 : ℤ) ≤ (j : ℤ) + 1 := by lia

private theorem exponent_le {δ A N : ℝ} {l D : ℤ} {jd : ℕ} (hδ : 0 ≤ δ) (hN : N ≤ -(l : ℝ) / 2)
    (hA : 0 ≤ D + 1 + A) :
    2 * δ * (((1 + D : ℤ) : ℝ) - ((l + jd + 4 : ℤ) : ℝ) + N + A) ≤ 3 * δ * (-(l : ℝ) + (D + 1 + A)) := by
  push_cast
  have h2 : (0 : ℝ) ≤ jd := Nat.cast_nonneg _
  have h1 : 1 + (D : ℝ) - (l + jd + 4) + N + A ≤ 3 / 2 * (-(l : ℝ) + (D + 1 + A)) := by
    linarith only [hN, h2, hA]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * δ by linarith only [hδ])
  linarith only [h3]

/-- (e.ord6.prob) from the bounds of the probabilities of the two events of `ω'`. -/
private theorem good_prob_of_bounds {d : ℕ} [NeZero d] (M : ABKModel d) (cstar : ℝ) (r : ℕ)
    {I : Finset ℤ} (K : ℝ) {jd : ℕ} {l : ℤ} (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r 0 I K)] (t : ℝ)
    {Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : ∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i))
    (h8 : ∀ i, ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
        (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8)
    {Good : Set (ℤ → ShellField d)} (hG : MeasurableSet Good)
    (hT : tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
        (Prod.fst ⁻¹' Good ∩ Prod.snd ⁻¹' farEvent M jd l t) ≤
      ENNReal.ofReal (1 / 50) * shellTilt M cstar r 0 I K Good)
    {δ δch c s A' B a : ℝ} (hδ : 0 < δ) (hc : 8 * δ ≤ c) (hs : 2 * B + A' + 1 / (3 * δ) ≤ s)
    (ha : a ≤ 3 * δ * (s + A')) (hN : 3 / 4 * (s - B) ≤ I.card)
    (hg : Real.exp (-a) ≤ (shellTilt M cstar r 0 I K).real Good)
    (hh : (shellTilt M cstar r 0 I K).real (likelihoodEvent M cstar r I K δch)ᶜ ≤
      Real.exp (-(c * I.card))) (hN0 : 0 ≤ s - B) :
    1 / 4 * Real.exp (-(3 * δ * (s + A'))) ≤
      (tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))).real
        (Prod.fst ⁻¹' (Good ∩ likelihoodEvent M cstar r I K δch) ∩
          Prod.snd ⁻¹' copyGoodEvent M jd l t Ξ) :=
  (final_exponent hδ hc hs ha hN hg hh hN0).trans (tiltCopyLaw_good_ge M cstar r K hI t
    (fun i ↦ (show NullMeasurable (Ξ i) M.P.toMeasure from
      (hΞ i).mono (outsideSigma_le_completedSigma M _) le_rfl).aemeasurable) h8 hG
    (measurableSet_likelihoodEvent M cstar r I K δch) hT)

/-- (e.ord6.prob) from the events of the blocks. -/
private theorem exists_good_of_events {d : ℕ} [NeZero d] {κ : Type} [Fintype κ] (cstar : ℝ)
    (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ} (hM : IsShellModel M γ cstar) {ε : ℝ} {L : ℤ}
    (hL : 0 ≤ L) (r : ℕ) {I : Finset ℤ} (K : ℝ) {jd : ℕ} {l : ℤ} (hI : ∀ k ∈ I, l < k)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (t : ℝ) {b c : κ → ℤ}
    (hb : ∀ j, l ≤ b j) {F : κ → Set (ℤ → ShellField d)} (hF : ∀ j, MeasurableSet (F j))
    (hFo : ∀ j, MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b c (.inr j)))] (F j))
    {T A δ δch cch B : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hrel : ∀ (V : Set (ℤ ⊕ κ)) (J : Finset (ℤ ⊕ κ)),
      ENNReal.ofReal (∏ v ∈ J, (1 - vertexWeight δ (l + jd + 4) v)) *
          shellTilt M cstar r 0 I K (⋂ v ∈ V \ J, (vertexEvent M ε L T (l + jd + 4) F v)ᶜ) ≤
        shellTilt M cstar r 0 I K (⋂ v ∈ V, (vertexEvent M ε L T (l + jd + 4) F v)ᶜ))
    (hpr : ∀ m : ℤ, l + jd + 4 ≤ m →
      Real.exp (-(2 * δ * (m - (l + jd + 4 : ℤ) + Fintype.card κ + A))) ≤
        (shellTilt M cstar r 0 I K).real {ω | Cutoff.LowerTailGood ω ∧
          (∀ i ≤ m, ω ∉ vertexEvent M ε L T (l + jd + 4) F (.inl i)) ∧ ∀ j, ω ∉ F j})
    {S : ℤ → (ℤ → ShellField d) → Prop} (hbd : ∀ ω, Cutoff.LowerTailGood ω → ∀ m : ℤ,
      (∀ i ≤ m + qibDs d, ω ∉ vertexEvent M ε L T (l + jd + 4) F (.inl i)) → S m ω)
    (hT : shellTilt M cstar r 0 I K (farEvent M jd l t) ≤
      ENNReal.ofReal ((1 - δ) ^ (qibN d + 9) / 50))
    (hsc : l ≤ l + jd + 4 ∧ l + jd + 4 ≤ 1 + qibDs d ∧ ∀ i, i ≤ 0 + qibDs d → i ≤ 1 + qibDs d)
    (hH : (shellTilt M cstar r 0 I K).real (likelihoodEvent M cstar r I K δch)ᶜ ≤
      Real.exp (-(cch * I.card)))
    (hδc : 8 * δ ≤ cch) (hcount : (Fintype.card κ : ℝ) ≤ -(l : ℝ) / 2)
    (hcard : 3 / 4 * (-(l : ℝ) - B) ≤ I.card) (hA : 0 ≤ qibDs d + 1 + A)
    (hs : 2 * B + (qibDs d + 1 + A) + 1 / (3 * δ) ≤ -(l : ℝ)) (hs' : 0 ≤ -(l : ℝ) - B) :
    ∃ Good : Set (ℤ → ShellField d), MeasurableSet Good ∧
      (∀ ω ∈ Good, Cutoff.LowerTailGood ω ∧ S 0 ω ∧ S 1 ω ∧ ∀ j, ω ∉ F j) ∧
      ∀ Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞,
        (∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) →
        (∀ i, ∀ᵐ ω ∂completedLaw M,
          condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
            (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8) →
        1 / 4 * Real.exp (-(3 * δ * (-(l : ℝ) + (qibDs d + 1 + A)))) ≤
          (tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))).real
            (Prod.fst ⁻¹' (Good ∩ likelihoodEvent M cstar r I K δch) ∩
              Prod.snd ⁻¹' copyGoodEvent M jd l t Ξ) := by
  have hprob : IsProbabilityMeasure (shellTilt M cstar r 0 I K) :=
    (shellTilt_spec cstar hcstar M hM r 0 I K).1
  obtain ⟨Good, hGood, hGm, hT⟩ := exists_good_of_vertices cstar hcstar M hM hL r K hI hjd t
    hb hF hFo ⟨hδ.1.le, hδ.2.trans_lt (by norm_num)⟩ (l + jd + 4) (1 + qibDs d) (hrel _ _) hT
  refine ⟨Good, hGood, fun ω hω ↦ ?_, fun Ξ hΞ h8 ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hGm ω).1 hω
    exact ⟨h1, hbd ω h1 0 fun i hi ↦ h2 i (hsc.2.2 i hi), hbd ω h1 1 h2, h3⟩
  exact good_prob_of_bounds M cstar r K hI t hΞ h8 hGood hT hδ.1 hδc hs
    (exponent_le hδ.1.le hcount hA) hcard ((hpr (1 + qibDs d) hsc.2.1).trans
      (measureReal_mono fun ω hω ↦ (hGm ω).2 hω)) hH hs'

/-- The complement of the likelihood event is the event of the likelihood estimate. -/
private theorem likelihoodEvent_compl_le {d : ℕ} [NeZero d] (M : ABKModel d) (cstar : ℝ) (r : ℕ) (I : Finset ℤ)
    (K δ : ℝ) {Q : Measure (ℤ → ShellField d)} [IsFiniteMeasure Q] {e : ℝ}
    (h : let L := cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure
      Q.real {ω | (K * deriv L K - L K + δ) * I.card <
        ∑ k ∈ I, (K * shellStrain cstar M.gamma r 0 k (ω k) - L K)} ≤ e) :
    Q.real (likelihoodEvent M cstar r I K δ)ᶜ ≤ e := by
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  exact not_le (α := ℝ)

/-- The choice of the smallest number of scales. -/
private theorem size_facts {jd : ℕ} {outer act spacer l : ℤ} {A' B δ : ℝ} (hδ : 0 < δ) (hA' : 0 ≤ A')
    (ha : 1 ≤ act) (hsp : 0 ≤ spacer) (hB : B = jd + 7 + outer + (act + spacer)) (hB0 : 0 ≤ B)
    (hl : l ≤ -⌈2 * B + A' + 1 / (3 * δ)⌉) :
    2 * B + A' + 1 / (3 * δ) ≤ -(l : ℝ) ∧ l + jd + 7 + outer ≤ 0 ∧ 0 ≤ -(l : ℝ) - B := by
  have hs1 : 2 * B + A' + 1 / (3 * δ) ≤ -(l : ℝ) := by
    refine (Int.le_ceil _).trans ?_
    have : ⌈2 * B + A' + 1 / (3 * δ)⌉ ≤ -l := by lia
    exact_mod_cast this
  have hδ3 : 0 < 1 / (3 * δ) := by positivity
  refine ⟨hs1, ?_, by linarith only [hs1, hδ3, hA', hB0]⟩
  have h1 : (0 : ℝ) ≤ act + spacer := by
    have : 0 ≤ act + spacer := by lia
    exact_mod_cast this
  have h2 : (l : ℝ) + jd + 7 + outer ≤ 0 := by linarith only [hs1, hδ3, hA', hB0, hB, h1]
  exact_mod_cast h2

/-- The size of the bottom of the blocks is nonnegative. -/
private theorem bottom_nonneg {jd : ℕ} {outer act spacer : ℤ} (ho : 1 ≤ outer) (ha : 1 ≤ act)
    (hsp : 0 ≤ spacer) : 0 ≤ (jd + 7 + outer + (act + spacer) : ℝ) := by
  have : (0 : ℤ) ≤ jd + 7 + outer + (act + spacer) := by lia
  exact_mod_cast this

/-- The block length is positive. -/
private theorem length_pos {outer act inner hom : ℤ} (ha : 1 ≤ act) (ho : 1 ≤ outer)
    (hi : 1 ≤ inner) (hh : 1 ≤ hom) : 0 < ((outer + act + inner + hom - 1 : ℤ) : ℝ) := by
  have : 0 < outer + act + inner + hom - 1 := by lia
  exact_mod_cast this

/-- **The probability of the good event for the sample and its copy** (e.ord6.prob), for the blocks of
Step 6b above the scale `l + j_d + 4`, `s = -l`. The constants `C_Y`, `C_hom`, `C`, `C_ch` depend only on
`d`, `c*`, `r` and `K₁`; `γ₁`, `S₁` and `C_g` depend also on `ε`, `δ`, `δ_ch`, `j_d`, the threshold `t` of the
errors and the integers of the blocks. For `γ ≤ γ₁` and `s ≥ S₁` there is an event `Good` of the shells such that:
* for `ω ∈ Good` the bounds of Step 6d hold for the fields `a_0` and `a_1` down to the scale
  `l + j_d + 4`, with `T = (1 + C_Y)/(δ (1-δ)^{2r+5})`, and (e.ord6.fluc) holds for every block;
* for all variables `Ξ_1, Ξ_2, Ξ_3` with `E[Ξ_i² | 𝒢] ≤ 8`, the event that `ω' ∈ Good`, the likelihood of
  `ω'` is at most its mean plus `δ_ch` per active shell, and `ω ∈ 𝖥_o`, has probability at least
  `(1/4) exp (-3δ(s + C_g))`. -/
theorem exists_tiltCopyLaw_good_prob (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (r : ℕ) (K₁ : ℝ) :
    ∃ CY Chom C Cch : ℝ, 0 < CY ∧ 8 ≤ Chom ∧ 1 ≤ C ∧ 0 < Cch ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ δch : ℝ, 0 < δch →
      8 * δ ≤ min 1 (δch / (2 * Cch)) * δch / 2 →
      ∀ jd : ℕ, 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 → ∀ t : ℝ, 0 < t →
      ∀ act outer inner hom spacer : ℤ, 1 ≤ act → 1 ≤ outer → 1 ≤ inner → 1 ≤ hom →
      outer + inner + hom + (r + 5) ≤ spacer + 1 → 3 * (act + spacer) ≤ 4 * act →
      Real.log (4 * d / δ) + (r + 5) ≤ outer + act + inner + hom →
      ∃ γ₁ > 0, ∃ S₁ : ℤ, ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
      ∀ L : ℤ, Chom * |Real.log ε| ≤ L → ∀ l : ℤ, l ≤ -S₁ →
      let G := copyBlocks act outer inner hom spacer jd l
      l + jd + 4 ≤ G.outerScale 0 + 2 ∧ (∀ k ∈ G.active, l < k) ∧
      ∀ K ∈ Set.Icc 0 K₁, let Q := shellTilt M cstar r 0 G.active K
      ∀ mean : ℤ → ShellField d,
      (∀ k x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) Q ∧
        mean k x i j = ∫ ω, ω k x i j ∂Q) →
      ∀ hv : ∀ j, G.innerScale j ≤ G.outerScale j,
      ∃ Good : Set (ℤ → ShellField d), MeasurableSet Good ∧
        (∀ ω ∈ Good, Cutoff.LowerTailGood ω ∧
          SampleBounds M C ((1 + CY) / (δ * (1 - δ) ^ (2 * r + 5))) ε L (l + jd + 4) 0 ω ∧
          SampleBounds M C ((1 + CY) / (δ * (1 - δ) ^ (2 * r + 5))) ε L (l + jd + 4) 1 ω ∧
          ∀ j ∈ Finset.Icc (1 : ℤ) G.count, BlockFluctuationBound M C
            (δ * (1 - δ) ^ ((G.outerScale j - G.cutoff j).toNat + r + 4))
            (b := G.cutoff j) (hv j) mean ω) ∧
        ∀ Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞,
          (∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) →
          (∀ i, ∀ᵐ ω ∂completedLaw M,
            condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
              (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8) →
          1 / 4 * Real.exp (-(3 * δ * (-(l : ℝ) + Cg))) ≤
            (tiltCopyLaw M cstar r 0 G.active K l (cube 0 (l + jd))).real
              (Prod.fst ⁻¹' (Good ∩ likelihoodEvent M cstar r G.active K δch) ∩
                Prod.snd ⁻¹' copyGoodEvent M jd l t Ξ) := by
  obtain ⟨CY, Chom, A, C, hCY, hChom, hA, hC, H⟩ := exists_tilt_goodVertices d hd cstar hcstar r K₁
  obtain ⟨Cch, hCch, Hch⟩ := OrderLowerBlock.exists_tilt_likelihood d cstar hcstar K₁
  refine ⟨CY, Chom, C, Cch, hCY, hChom, hC, hCch, ?_⟩
  intro ε hε δ hδ δch hδch hδc jd hjd t ht act outer inner hom spacer ha ho hi hh hs hact hlen
  have h1δ : 0 < 1 - δ := by linarith only [hδ.2]
  obtain ⟨γ₁, hγ₁, H⟩ := H ε hε δ hδ
  obtain ⟨γ₂, hγ₂, HT⟩ := exists_farEvent_le d cstar hcstar jd ht
    (show 0 < (1 - δ) ^ (qibN d + 9) / 50 by positivity)
  set len : ℤ := outer + act + inner + hom - 1 with hlen'
  have hlen0 : 0 < (len : ℝ) := length_pos ha ho hi hh
  have hsp : 0 ≤ spacer := by lia
  have hDz : 0 ≤ qibDs d := by unfold qibDs; positivity
  have hA'0 : 0 ≤ (qibDs d : ℝ) + 1 + A := by
    have hD0 : (0 : ℝ) ≤ qibDs d := by exact_mod_cast hDz
    positivity
  have hB0 := bottom_nonneg (jd := jd) ho ha hsp
  refine ⟨min (min γ₁ γ₂) (1 / (2 * len)), by positivity,
    ⌈2 * (jd + 7 + outer + (act + spacer) : ℝ) + (qibDs d + 1 + A) + 1 / (3 * δ)⌉, qibDs d + 1 + A,
    hA'0, ?_⟩
  intro γ M hM hR hγ L hL l hl G
  obtain ⟨hs1, hl', hs2⟩ := size_facts hδ.1 hA'0 ha hsp rfl hB0 hl
  obtain ⟨hcut, hactive, hl0, hcount, hcard⟩ :=
    copyBlocks_scales (r := r) ha ho hi hh hs hact hl'
  refine ⟨hl0, hactive, ?_⟩
  intro K hK Q mean hmean hv
  have hL0 : 0 ≤ L := by
    have : (0 : ℝ) ≤ L := (mul_nonneg (by linarith only [hChom]) (abs_nonneg _)).trans hL
    exact_mod_cast this
  have hK1 : |K| ≤ K₁ := by rw [abs_of_nonneg hK.1]; exact hK.2
  have hprob : IsProbabilityMeasure Q := (shellTilt_spec cstar hcstar M hM r 0 G.active K).1
  let b : Fin G.count → ℤ := fun j ↦ G.cutoff ((j : ℕ) + 1)
  let c : Fin G.count → ℤ := fun j ↦ G.outerScale ((j : ℕ) + 1)
  obtain ⟨hbl, hgap, hblock, hη⟩ := copyBlocks_conditions (d := d) (l := l) (jd := jd) hδ ha ho hi hh hs
    hlen (hγ.trans (min_le_right _ _))
  obtain ⟨F, hF, hFo, hFb, H⟩ := H γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) L hL
    G.active K hK1 mean hmean (Fin G.count) b c (fun j ↦ G.innerScale ((j : ℕ) + 1)) hbl
    (fun j ↦ hv _) hgap hblock hη
  obtain ⟨hrel, hpr, hbd⟩ := H (l + jd + 4)
  have hTfar : shellTilt M cstar r 0 G.active K (farEvent M jd l t) ≤
      ENNReal.ofReal ((1 - δ) ^ (qibN d + 9) / 50) := by
    rw [shellTilt_farEvent cstar hcstar M hM r 0 K jd hactive t]
    exact HT γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) l
  have hsc := scale_facts hl' ho hDz
  have hH := likelihoodEvent_compl_le M cstar r G.active K δch
    ((Hch M γ hM r 0 G.active K hK).2.2 δch hδch)
  have hcount' : (Fintype.card (Fin G.count) : ℝ) ≤ -(l : ℝ) / 2 := by
    rw [Fintype.card_fin]; exact hcount
  obtain ⟨Good, hGood, hGm, hP⟩ := exists_good_of_events (κ := Fin G.count) cstar hcstar M hM hL0 r K
    hactive hjd t (b := b) (c := c) (fun j ↦ hsc.1.trans (hcut _ (one_le_natCast_add_one j))) hF hFo hδ
    hrel hpr hbd hTfar hsc hH hδc hcount' hcard hA'0 hs1 hs2
  refine ⟨Good, hGood, fun ω hω ↦ ?_, hP⟩
  obtain ⟨h1, h2, h3, h4⟩ := hGm ω hω
  exact ⟨h1, h2, h3, forall_Icc_of_fin fun j ↦ hFb ω j (h4 j)⟩

end QuenchedIntermittency.OrderLowerCopy
