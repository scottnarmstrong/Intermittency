module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.FarIndependence
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodEvent
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The relative local lemma for the far errors of the copy

Section 11, Step 6g (`12-order.tex:374–379`), centred at `0`. Let `𝒥` be the set of the vertices `𝖡_i`,
`l + j_d - 1 ≤ i ≤ l + max(D_*, j_d + 5)`; it has at most `D_* + 7` elements. The other vertices, and all the
vertices of blocks above `l`, observe only the shells above `l` and the shells `≤ l` close to the window or
far from it. So they are independent of the event `𝖳` of the far errors of the copy, and the relative bound of
the local lemma, which costs the factor `(1 - δ)^{D_* + 7}`, gives `P_K[𝖳 ∩ 𝖦] ≤ P_K[𝖦]/50` for the event `𝖦`
that no vertex occurs.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root QuenchedIntermittency.Separation
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

variable {d : ℕ} {κ : Type}

/-- The finite set `𝒥` of the vertices which may observe the shells `≤ l` between the window and
`U_*`. -/
@[expose] def middleVertices (κ : Type) (d jd : ℕ) (l : ℤ) : Finset (ℤ ⊕ κ) :=
  (Finset.Icc (l + jd - 1) (l + max (qibDs d) (jd + 5))).map Function.Embedding.inl

theorem card_middleVertices_le (κ : Type) (d jd : ℕ) (l : ℤ) :
    (middleVertices κ d jd l).card ≤ qibN d + 9 := by
  have h : qibDs d = qibN d + 2 := rfl
  rw [middleVertices, Finset.card_map, Int.card_Icc]
  lia

/-- The vertices off `𝒥` observe the shells above `l`, and the others near the window or far from it. -/
theorem vertexRead_subset_offRead {jd : ℕ} {l : ℤ} {b c : κ → ℤ} (hb : ∀ j, l ≤ b j) {v : ℤ ⊕ κ}
    (hv : v ∉ middleVertices κ d jd l) (k : ℤ) : vertexRead d b c v k ⊆ offRead d jd l k := by
  have hD : qibDs d = qibN d + 2 := rfl
  intro z hz
  rcases lt_or_ge l k with hk | hk
  · exact .inr (.inl hk)
  rcases v with i | j
  · have hi : i < l + jd - 1 ∨ l + max (qibDs d) (jd + 5) < i := by
      by_contra h
      push Not at h
      exact hv (Finset.mem_map.2 ⟨i, Finset.mem_Icc.2 h, rfl⟩)
    have hz' : z ∈ qibRead d i k := hz
    rcases hi with hi | hi
    · refine .inl ⟨hk, ?_⟩
      have h1 : ‖z‖ ≤ 11 / 10 * (3 : ℝ) ^ i := by
        rcases hz' with ⟨-, -, h⟩ | ⟨-, h⟩
        · exact h.le
        · have h := mem_cube_iff_norm_sub_lt.1 h
          rw [sub_zero] at h
          linarith only [h, zpow_pos (three_pos (α := ℝ)) i]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) (by lia)) (by norm_num))
    · refine .inr (.inr ?_)
      rcases hz' with ⟨-, h, -⟩ | ⟨h, -⟩
      · have h2 : (3 : ℝ) ^ (l + jd + 6) ≤ 3 ^ i := zpow_le_zpow_right₀ (by norm_num) (by lia)
        rw [zpow_sub_one₀ three_ne_zero] at h
        linarith only [h, h2]
      · have h' : k = i - qibDs d := h
        lia
  · have h : b j < k := hz.1
    exact absurd (hb j) (by lia)

/-- An intersection of complements of vertices which avoid `𝒥` observes `offRead`. -/
private theorem measurableSet_iInter_compl [Countable κ] (M : ABKModel d) {jd : ℕ} {l : ℤ} {b c : κ → ℤ}
    (hb : ∀ j, l ≤ b j) {B : ℤ ⊕ κ → Set (ℤ → ShellField d)}
    (hB : ∀ v, MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b c v))] (B v))
    (V : Set (ℤ ⊕ κ)) :
    MeasurableSet[completion M.P.toMeasure (shellObs (offRead d jd l))]
      (⋂ v ∈ V \ (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (B v)ᶜ) := by
  refine @MeasurableSet.biInter _ _ (completion M.P.toMeasure (shellObs (offRead d jd l))) _ _
    (Set.to_countable _) fun v hv ↦ @MeasurableSet.compl _ _ (completion M.P.toMeasure _) ?_
  exact completion_mono _ (shellObs_mono (vertexRead_subset_offRead hb hv.2)) _ (hB v)

/-- **The relative local lemma** (e.ord6.lll) for the far errors of the copy. Let `B` be the events of
the vertices, `V` a set of vertices, and suppose that the vertices of `𝒥` can be added at the cost of
the factor `∏_𝒥 (1 - x_v)`. If `P_K[𝖳] ≤ (1-δ)^{D_* + 7}/50`, then the event `𝖳` at the copy `ω` and the
event that no vertex of `V` occurs at `ω'` satisfy `P_K[𝖳 ∩ 𝖦] ≤ P_K[𝖦]/50`. -/
theorem tiltCopyLaw_good_inter_farEvent_le [NeZero d] [Countable κ] (cstar : ℝ) (hcstar : 0 < cstar)
    (M : ABKModel d) {γ : ℝ} (hM : IsShellModel M γ cstar) (r : ℕ) {I : Finset ℤ} (K : ℝ) {jd : ℕ}
    {l : ℤ} (hI : ∀ k ∈ I, l < k) (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (t : ℝ)
    {b c : κ → ℤ} (hb : ∀ j, l ≤ b j) {B : ℤ ⊕ κ → Set (ℤ → ShellField d)}
    (hB : ∀ v, MeasurableSet[completion M.P.toMeasure (shellObs (vertexRead d b c v))] (B v))
    {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (n : ℤ) (V : Set (ℤ ⊕ κ))
    (hrel : ENNReal.ofReal (∏ v ∈ middleVertices κ d jd l, (1 - vertexWeight δ n v)) *
        shellTilt M cstar r 0 I K (⋂ v ∈ V \ (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (B v)ᶜ) ≤
      shellTilt M cstar r 0 I K (⋂ v ∈ V, (B v)ᶜ))
    (hT : shellTilt M cstar r 0 I K (farEvent M jd l t) ≤
      ENNReal.ofReal ((1 - δ) ^ (qibN d + 9) / 50)) :
    tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
        (Prod.fst ⁻¹' (⋂ v ∈ V, (B v)ᶜ) ∩ Prod.snd ⁻¹' farEvent M jd l t) ≤
      ENNReal.ofReal (1 / 50) * shellTilt M cstar r 0 I K (⋂ v ∈ V, (B v)ᶜ) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hprod : (1 - δ) ^ (qibN d + 9) ≤ ∏ v ∈ middleVertices κ d jd l, (1 - vertexWeight δ n v) :=
    calc (1 - δ) ^ (qibN d + 9) ≤ (1 - δ) ^ (middleVertices κ d jd l).card :=
          pow_le_pow_of_le_one h1δ.le (sub_le_self _ hδ.1) (card_middleVertices_le κ d jd l)
      _ = ∏ _v ∈ middleVertices κ d jd l, (1 - δ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ h1δ.le) fun v _ ↦
          sub_le_sub_left (vertexWeight_bounds hδ.1 n v).2 _
  calc _ ≤ tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
        (Prod.fst ⁻¹' (⋂ v ∈ V \ (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (B v)ᶜ) ∩
          Prod.snd ⁻¹' farEvent M jd l t) :=
        measure_mono (Set.inter_subset_inter_left _
          (Set.preimage_mono (Set.biInter_subset_biInter_left Set.sdiff_subset)))
    _ = shellTilt M cstar r 0 I K (⋂ v ∈ V \ (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (B v)ᶜ) *
          shellTilt M cstar r 0 I K (farEvent M jd l t) :=
        tiltCopyLaw_inter_farEvent cstar hcstar M hM r 0 K hI hjd t
          (measurableSet_iInter_compl M hb hB V)
    _ ≤ shellTilt M cstar r 0 I K (⋂ v ∈ V \ (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (B v)ᶜ) *
          ENNReal.ofReal ((1 - δ) ^ (qibN d + 9) / 50) := mul_le_mul' le_rfl hT
    _ = ENNReal.ofReal (1 / 50) * (ENNReal.ofReal ((1 - δ) ^ (qibN d + 9)) *
          shellTilt M cstar r 0 I K (⋂ v ∈ V \ (middleVertices κ d jd l : Set (ℤ ⊕ κ)), (B v)ᶜ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), mul_comm, div_eq_inv_mul, one_div]
    _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' (ENNReal.ofReal_le_ofReal hprod) le_rfl).trans hrel)

end QuenchedIntermittency.OrderLowerCopy
