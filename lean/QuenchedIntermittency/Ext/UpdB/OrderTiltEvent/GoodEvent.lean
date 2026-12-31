module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Graph
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Variables
public import QuenchedIntermittency.Separation.Background.Prob.Weights
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.LocalLemma
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.VariableMoments

/-! # The good event of the tilted law

Section 11, Step 6c, (e.ord6.lll) for the events of the tilt and (e.ord6.G) (`12-order.tex:296, 303–316`). The
events are `𝖡_i = {Y_i > T/w_i}`, `w_i = 3^{-s (n-i)₊/2}`, and events `𝖥_j` of the shells of disjoint blocks.
With `T = C_Y/(δ (1-δ)^{2r+5})` and `P_K[𝖥_j] ≤ δ (1-δ)^{l_j - b_j + r + 4}`, adding finitely many vertices to
a set of vertices costs the factor `∏ (1 - x_v)`, `x(𝖡_i) = w_i δ`, `x(𝖥_j) = δ`, and the probability that no
vertex `𝖡_i`, `i ≤ m`, and no `𝖥_j` occurs is at least `exp (-2δ (m - n + #blocks + A))`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} {κ : Type}

/-- The events of the vertices: `Y_i > T/w_i` for a scale `i`, and `F j` for a block `j`. -/
@[expose] def vertexEvent [NeZero d] (M : ABKModel d) (ε : ℝ) (L : ℤ) (T : ℝ) (n : ℤ)
    (F : κ → Set (ℤ → ShellField d)) : ℤ ⊕ κ → Set (ℤ → ShellField d)
  | .inl i => {ω | ENNReal.ofReal (T / qibWeight n i) < tiltY M ε L ω i}
  | .inr j => F j

/-- The numbers of the local lemma: `w_i δ` for a scale `i`, and `δ` for a block. -/
@[expose] noncomputable def vertexWeight (δ : ℝ) (n : ℤ) : ℤ ⊕ κ → ℝ
  | .inl i => qibWeight n i * δ
  | .inr _ => δ

theorem vertexWeight_bounds {δ : ℝ} (hδ : 0 ≤ δ) (n : ℤ) (v : ℤ ⊕ κ) :
    0 ≤ vertexWeight δ n v ∧ vertexWeight δ n v ≤ δ := by
  rcases v with i | j
  · obtain ⟨h1, h2⟩ := qibWeight_bounds n i
    exact ⟨mul_nonneg h1.le hδ, mul_le_of_le_one_left hδ h2⟩
  · exact ⟨hδ, le_rfl⟩

open Classical in
/-- The vertices joined to a vertex. -/
private noncomputable def vertexNbr [Fintype κ] (d r : ℕ) (b l : κ → ℤ) :
    ℤ ⊕ κ → Finset (ℤ ⊕ κ)
  | .inl i => ((Finset.Ioo (i - (r + 3)) (i + (r + 3))).erase i).disjSum
      (Finset.univ.filter fun j ↦ ¬VertexFar d r b l (.inl i) (.inr j))
  | .inr j => (Finset.Ioo (b j + qibN d) (l j + qibDs d + r + 3)).disjSum ∅

private theorem far_of_notMem_nbr [Fintype κ] {r : ℕ} {b l : κ → ℤ} {u v : ℤ ⊕ κ}
    (hne : u ≠ v) (h : u ∉ vertexNbr d r b l v) : VertexFar d r b l v u := by
  classical
  rcases v with i | j <;> rcases u with i' | j' <;>
    simp only [vertexNbr, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_erase,
      Finset.mem_Ioo, Finset.mem_filter, Finset.mem_univ, true_and, not_not, ne_eq,
      Sum.inl.injEq, Sum.inr.injEq] at hne h ⊢
  · change (r : ℤ) + 3 ≤ |i - i'|
    rw [le_abs]
    lia
  · exact h
  · change i' ≤ b j + qibN d ∨ l j + qibDs d + r + 3 ≤ i'
    lia
  · exact fun h' ↦ hne h'.symm

private theorem pow_le_prod_nbr [Fintype κ] {r : ℕ} {b l : κ → ℤ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (n : ℤ) {v : ℤ ⊕ κ} {N : ℕ} (hN : (vertexNbr d r b l v).card ≤ N) :
    (1 - δ) ^ N ≤ ∏ u ∈ vertexNbr d r b l v, (1 - vertexWeight δ n u) := by
  have h0 : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  calc (1 - δ) ^ N ≤ (1 - δ) ^ (vertexNbr d r b l v).card :=
        pow_le_pow_of_le_one h0 (sub_le_self _ hδ) hN
    _ = ∏ u ∈ vertexNbr d r b l v, (1 - δ) := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ h0) fun u _ ↦
        sub_le_sub_left (vertexWeight_bounds hδ n u).2 _

private theorem card_nbr_scale_le [Fintype κ] {r : ℕ} {b l : κ → ℤ}
    (hgap : Pairwise fun j j' ↦ l j + r + 5 ≤ b j' ∨ l j' + r + 5 ≤ b j) (i : ℤ) :
    (vertexNbr d r b l (.inl i)).card ≤ 2 * r + 5 := by
  classical
  have h1 : ((Finset.Ioo (i - (r + 3)) (i + (r + 3))).erase i).card ≤ 2 * r + 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Ioo.2 ⟨by lia, by lia⟩), Int.card_Ioo]
    lia
  have h2 : (Finset.univ.filter fun j ↦ ¬VertexFar d r b l (.inl i) (.inr j)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun j hj j' hj' ↦ ?_
    by_contra hne
    have h3 : ¬(i ≤ b j + qibN d ∨ l j + qibDs d + r + 3 ≤ i) := (Finset.mem_filter.1 hj).2
    have h4 : ¬(i ≤ b j' + qibN d ∨ l j' + qibDs d + r + 3 ≤ i) := (Finset.mem_filter.1 hj').2
    have h5 := hgap hne
    have hD : qibDs d = qibN d + 2 := rfl
    lia
  rw [vertexNbr, Finset.card_disjSum]
  lia

private theorem card_nbr_block [Fintype κ] {r : ℕ} {b l : κ → ℤ} (j : κ) (h : b j ≤ l j) :
    (vertexNbr d r b l (.inr j)).card = (l j - b j).toNat + r + 4 := by
  have hD : qibDs d = qibN d + 2 := rfl
  rw [vertexNbr, Finset.card_disjSum, Finset.card_empty, Int.card_Ioo]
  lia

/-- **(e.ord6.lll) for the events of the tilt**, for a bound `C_Y` of the first moments: adding a finite
set `J` of vertices to a set `V` of vertices costs at most the factor `∏_J (1 - x_v)`. -/
theorem vertexEvent_relative [NeZero d] [Fintype κ] [DecidableEq κ] (cstar : ℝ) (hcstar : 0 < cstar)
    (M : ABKModel d) {γ : ℝ} (hM : IsShellModel M γ cstar) {ε : ℝ} {L : ℤ} (hL : 0 ≤ L) (r : ℕ)
    (I : Finset ℤ) (K : ℝ) {CY δ : ℝ} (hCY : 0 < CY) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hY : ∀ i, ∫⁻ ω, tiltY M ε L ω i ∂shellTilt M cstar r 0 I K ≤ ENNReal.ofReal CY) (n : ℤ)
    {b l : κ → ℤ} (hbl : ∀ j, b j ≤ l j)
    (hgap : Pairwise fun j j' ↦ l j + r + 5 ≤ b j' ∨ l j' + r + 5 ≤ b j)
    {F : κ → Set (ℤ → ShellField d)} (hF : ∀ j, MeasurableSet (F j))
    (hFo : ∀ j, MeasurableSet[completion M.P.toMeasure
      (shellObs (vertexRead d b l (.inr j)))] (F j))
    (hFp : ∀ j, (shellTilt M cstar r 0 I K).real (F j) ≤
      δ * (1 - δ) ^ ((l j - b j).toNat + r + 4))
    (V : Set (ℤ ⊕ κ)) (J : Finset (ℤ ⊕ κ)) :
    let A := vertexEvent M ε L (CY / (δ * (1 - δ) ^ (2 * r + 5))) n F
    ENNReal.ofReal (∏ v ∈ J, (1 - vertexWeight δ n v)) *
        shellTilt M cstar r 0 I K (⋂ v ∈ V \ J, (A v)ᶜ) ≤
      shellTilt M cstar r 0 I K (⋂ v ∈ V, (A v)ᶜ) := by
  intro A
  have hprob := (shellTilt_spec cstar hcstar M hM r 0 I K).1
  set Q := shellTilt M cstar r 0 I K with hQ
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hA (v : ℤ ⊕ κ) : MeasurableSet (A v) := by
    rcases v with i | j
    · exact measurableSet_lt measurable_const (measurable_tiltY M ε L i)
    · exact hF j
  have hAo (v : ℤ ⊕ κ) :
      MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b l v))] (A v) := by
    rcases v with i | j
    · exact measurable_tiltY_shellObs M ε hL i measurableSet_Ioi
    · exact hFo j
  refine lll_relative_countable Q hA (vertexNbr d r b l) (fun v S hS ↦ ?_)
    (fun v ↦ ⟨(vertexWeight_bounds hδ.1.le n v).1,
      (vertexWeight_bounds hδ.1.le n v).2.trans_lt hδ.2⟩) (fun v ↦ ?_) V J
  · have h1 := indep_vertexRead_shellTilt cstar hcstar M hM r I K
      (fun j j' h ↦ (hgap h).imp (fun h ↦ by lia) fun h ↦ by lia) v (S : Set (ℤ ⊕ κ))
      fun u hu ↦ far_of_notMem_nbr (hS u hu).1 (hS u hu).2
    refine (Indep_iff _ _ _).1 h1 _ _ (hAo v) (.biInter S.countable_toSet fun u hu ↦ ?_)
    exact (completion_mono _ (shellObs_mono fun k ↦ Set.subset_biUnion_of_mem
      (u := fun u ↦ vertexRead d b l u k) hu) _ (hAo u)).compl
  · rcases v with i | j
    · obtain ⟨hw0, -⟩ := qibWeight_bounds n i
      set w := qibWeight n i with hw
      set c := δ * (1 - δ) ^ (2 * r + 5) with hc
      have hc0 : 0 < c := by have := hδ.1; positivity
      have hT : 0 < CY / c / w := by positivity
      have h1 : Q (A (.inl i)) ≤ ENNReal.ofReal (w * c) := by
        refine (meas_ge_le_lintegral_div (measurable_tiltY M ε L i).aemeasurable
          (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top).trans' (measure_mono fun ω hω ↦ ?_)
          |>.trans ((ENNReal.div_le_div_right (hY i) _).trans_eq ?_)
        · have h3 : ENNReal.ofReal (CY / c / w) < tiltY M ε L ω i := hω
          exact h3.le
        · rw [← ENNReal.ofReal_div_of_pos hT]
          congr 1
          field_simp
      have h2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      refine h2.trans ?_
      rw [hc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_prod_nbr hδ.1.le hδ.2.le n
        (card_nbr_scale_le hgap i)) (mul_nonneg hw0.le hδ.1.le)
    · exact (hFp j).trans (mul_le_mul_of_nonneg_left (pow_le_prod_nbr hδ.1.le hδ.2.le n
        (card_nbr_block j (hbl j)).le) hδ.1.le)

/-- The sum of the weights `w_i`, `i ≤ m`. -/
private theorem exists_sum_weight_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n m : ℤ), n ≤ m → ∀ J : Finset ℤ,
    (∀ i ∈ J, i ≤ m) → ∑ i ∈ J, qibWeight n i ≤ m - n + A := by
  obtain ⟨B, hB, h⟩ := qibackB_weightProduct 0 le_rfl
  refine ⟨8 * B, by positivity, fun n m hnm J hJ ↦ ?_⟩
  classical
  let J₁ := J.filter (· ≤ n)
  let J₂ := J.filter fun i ↦ ¬i ≤ n
  have h2 : ∑ i ∈ J₂, qibWeight n i ≤ m - n := by
    have h3 : J₂ ⊆ Finset.Ioc n m := fun i hi ↦ by
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_Ioc.2 ⟨not_le.1 h5, hJ i h4⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (qibWeight_bounds n i).2).trans ?_
    rw [nsmul_one]
    have h4 := Finset.card_le_card h3
    rw [Int.card_Ioc] at h4
    have h5 : (J₂.card : ℤ) ≤ m - n := by lia
    exact_mod_cast h5
  have h1 : ∑ i ∈ J₁, qibWeight n i ≤ 8 * B := by
    obtain ⟨lo, hlo⟩ : ∃ lo : ℤ, ∀ i ∈ J₁, lo ≤ i := J₁.bddBelow
    have h3 : J₁ ⊆ Finset.Icc lo (n + 0) := fun i hi ↦ Finset.mem_Icc.2
      ⟨hlo i hi, by rw [add_zero]; exact (Finset.mem_filter.1 hi).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3
      fun i _ _ ↦ (qibWeight_bounds n i).1.le).trans ?_
    have h4 := h lo n n le_rfl
    have h5 : ∏ i ∈ Finset.Icc lo (n + 0), (1 - qibWeight n i / 8) ≤
        Real.exp (∑ i ∈ Finset.Icc lo (n + 0), -(qibWeight n i / 8)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ Real.one_sub_le_exp_neg _
      linarith only [(qibWeight_bounds n i).2]
    have h6 := Real.exp_le_exp.1 (h4.trans h5)
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, sub_self, zero_add] at h6
    linarith only [h6]
  rw [← Finset.sum_filter_add_sum_filter_not J (· ≤ n)]
  linarith only [h1, h2]

/-- `1 - x ≥ e^{-2x}` for `x ≤ 1/2`. -/
private theorem exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 : 0 < 1 - x := by linarith only [h1]
  rw [← Real.le_log_iff_exp_le h2]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h2)
  rw [neg_le, neg_sub, sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h2]
  nlinarith only [h0, h1]

/-- **The good event of the tilted law** (e.ord6.G). There are `C_Y`, `C_hom` and `A`, depending only on
`d`, `c*`, `r` and an upper bound `K₁` of `|K|`, such that the following holds for `ε ∈ (0, 1/2]`,
`γ ≤ γ₁(ε)`, `L ≥ C_hom |log ε|` and `δ ∈ (0, 1/2]`. Let `(b_j, l_j]` be finitely many blocks of scales with
gaps at least `r + 5`, and `F j` an event of the shells of the block `j` on the closed cube `□_{l_j}` with
`P_K[F j] ≤ δ (1-δ)^{l_j - b_j + r + 4}`. Then the relative bound of the local lemma holds for the events
`Y_i > T/w_i`, `T = C_Y/(δ (1-δ)^{2r+5})`, and `F j`; and for `n ≤ m`, with probability at least
`exp (-2δ (m - n + #blocks + A))`, the series of the shells converges and none of the events with
`i ≤ m` and none of the events `F j` occurs. -/
theorem exists_tilt_goodEvent (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (r : ℕ) (K₁ : ℝ) :
    ∃ CY Chom A : ℝ, 0 < CY ∧ 8 ≤ Chom ∧ 0 ≤ A ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > 0,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
      ∀ L : ℤ, Chom * |Real.log ε| ≤ L → ∀ (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ →
      ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b l : κ → ℤ),
      (∀ j, b j ≤ l j) → (Pairwise fun j j' ↦ l j + r + 5 ≤ b j' ∨ l j' + r + 5 ≤ b j) →
      ∀ F : κ → Set (ℤ → ShellField d), (∀ j, MeasurableSet (F j)) →
      (∀ j, MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b l (.inr j)))] (F j)) →
      (∀ j, (shellTilt M cstar r 0 I K).real (F j) ≤ δ * (1 - δ) ^ ((l j - b j).toNat + r + 4)) →
      ∀ n : ℤ,
      let Q := shellTilt M cstar r 0 I K
      let B := vertexEvent M ε L (CY / (δ * (1 - δ) ^ (2 * r + 5))) n F
      (∀ (V : Set (ℤ ⊕ κ)) (J : Finset (ℤ ⊕ κ)),
        ENNReal.ofReal (∏ v ∈ J, (1 - vertexWeight δ n v)) * Q (⋂ v ∈ V \ J, (B v)ᶜ) ≤
          Q (⋂ v ∈ V, (B v)ᶜ)) ∧
      ∀ m : ℤ, n ≤ m → Real.exp (-(2 * δ * (m - n + Fintype.card κ + A))) ≤
        Q.real {ω | Cutoff.LowerTailGood ω ∧ (∀ i ≤ m, ω ∉ B (.inl i)) ∧ ∀ j, ω ∉ F j} := by
  obtain ⟨CY, Chom, hCY, hChom, h⟩ := exists_lintegral_tiltY_le d cstar hcstar r K₁
  obtain ⟨A, hA, hw⟩ := exists_sum_weight_le
  refine ⟨CY, Chom, A, hCY, hChom, hA, fun ε hε ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h ε hε
  refine ⟨γ₁, hγ₁, ?_⟩
  intro γ M hM hR hγ L hL I K hK δ hδ κ _ _ b l hbl hgap F hF hFo hFp n Q B
  have hL0 : 0 ≤ L := by
    have : (0 : ℝ) ≤ L := (mul_nonneg (by linarith only [hChom]) (abs_nonneg _)).trans hL
    exact_mod_cast this
  have hprob : IsProbabilityMeasure Q := (shellTilt_spec cstar hcstar M hM r 0 I K).1
  have hrel := vertexEvent_relative cstar hcstar M hM hL0 r I K hCY
    ⟨hδ.1, hδ.2.trans_lt (by norm_num)⟩ (h₁ γ M hM hR hγ L hL I K hK) n hbl hgap hF hFo hFp
  refine ⟨hrel, fun m hnm ↦ ?_⟩
  let V : Set (ℤ ⊕ κ) := {v | ∀ i, v = .inl i → i ≤ m}
  have hBm (v : ℤ ⊕ κ) : MeasurableSet (B v) := by
    rcases v with i | j
    · exact measurableSet_lt measurable_const (measurable_tiltY M ε L i)
    · exact hF j
  have h2 : ENNReal.ofReal (Real.exp (-(2 * δ * (m - n + Fintype.card κ + A)))) ≤
      Q (⋂ v ∈ V, (B v)ᶜ) := by
    rw [Set.biInter_eq_iInter V fun v _ ↦ (B v)ᶜ]
    refine le_measure_iInter_of_finset Q (B := fun v : V ↦ (B v)ᶜ) (fun v ↦ (hBm v).compl)
      fun S ↦ ?_
    let S' := S.map (Function.Embedding.subtype (· ∈ V))
    have h3 := hrel (S' : Set (ℤ ⊕ κ)) S'
    simp only [Set.sdiff_self, Set.mem_empty_iff_false, Set.iInter_of_empty, Set.iInter_univ] at h3
    rw [hprob.measure_univ, mul_one] at h3
    have h4 : (⋂ v ∈ (S' : Set (ℤ ⊕ κ)), (B v)ᶜ) = ⋂ v ∈ S, (B v.1)ᶜ := by
      ext ω
      simp [S']
    refine (ENNReal.ofReal_le_ofReal ?_).trans (h3.trans_eq (congrArg Q h4))
    have h5 : ∑ v ∈ S', vertexWeight δ n v ≤ δ * (m - n + Fintype.card κ + A) := by
      have h6 : S' ⊆ S'.toLeft.disjSum Finset.univ := fun v hv ↦ by
        rcases v with i | j
        · exact Finset.inl_mem_disjSum.2 (Finset.mem_toLeft.2 hv)
        · exact Finset.inr_mem_disjSum.2 (Finset.mem_univ j)
      refine (Finset.sum_le_sum_of_subset_of_nonneg h6
        fun v _ _ ↦ (vertexWeight_bounds hδ.1.le n v).1).trans ?_
      rw [Finset.sum_disjSum]
      have h7 := hw n m hnm S'.toLeft fun i hi ↦ by
        obtain ⟨v, -, hv⟩ := Finset.mem_map.1 (Finset.mem_toLeft.1 hi)
        exact v.2 i hv
      have h8 := mul_le_mul_of_nonneg_right h7 hδ.1.le
      rw [Finset.sum_mul] at h8
      change ∑ i ∈ S'.toLeft, qibWeight n i * δ + ∑ _j : κ, δ ≤ _
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      linarith only [h8]
    calc _ ≤ Real.exp (∑ v ∈ S', -(2 * vertexWeight δ n v)) := by
          refine Real.exp_le_exp.2 ?_
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          linarith only [h5]
      _ = ∏ v ∈ S', Real.exp (-(2 * vertexWeight δ n v)) := Real.exp_sum _ _
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
          exp_neg_two_mul_le (vertexWeight_bounds hδ.1.le n v).1
            ((vertexWeight_bounds hδ.1.le n v).2.trans hδ.2)
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  have hac : Q ≪ M.P.toMeasure := by
    unfold Q shellTilt; exact tilted_absolutelyContinuous _ _
  refine h2.trans (measure_mono_ae ?_)
  filter_upwards [hac.ae_le (Cutoff.ae_lowerTailGood M)] with ω hω hωV
  have h3 := Set.mem_iInter₂.1 hωV
  exact ⟨hω, fun i hi ↦ h3 (.inl i) fun i' h ↦ by cases h; exact hi,
    fun j ↦ h3 (.inr j) fun i' h ↦ by cases h⟩

end QuenchedIntermittency.OrderTiltEvent
