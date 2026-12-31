module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Maximal.Sigma
import QuenchedIntermittency.Lower.Bad.Counting
import ScalarMultifractal.Thin.Block.TileProb

/-! # Independence along a chain of windows (Lemma 9.9, Step 2 (3))

Source: `sections/09-thin.tex:106`. Let `E_i` be events of the shells of the scales at most `m_i` on
sets `U_i`, and let `U_i` be at distance at least `√d 3^{n_i}` from a set `W_i` which contains the
earlier `U_j`, with `m_j ≤ n_i ≤ m_i` for `j < i`. Then the events are independent, and at least `r` of
`T` such events of probability at most `p` occur with probability at most `2^T p^r`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The product rule along a chain. -/
private theorem measure_biInter_chain {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    {T : ℕ} {m n : Fin T → ℤ} {U W : Fin T → Set (Vec d)} (hU : ∀ i, MeasurableSet (U i))
    (hW : ∀ i, MeasurableSet (W i)) (hnm : ∀ i, n i ≤ m i) (hmn : ∀ i j, i < j → m i ≤ n j)
    (hUW : ∀ i j, i < j → U i ⊆ W j)
    (hdist : ∀ i, ∀ x ∈ W i, ∀ x' ∈ U i, √d * (3 : ℝ) ^ n i ≤ vecNorm (x - x'))
    {E : Fin T → Set (ℤ → ShellField d)} (hE : ∀ i, MeasurableSet[sigmaLE M (m i) (U i)] (E i))
    (S : Finset (Fin T)) : M.P.toMeasure (⋂ i ∈ S, E i) = ∏ i ∈ S, M.P.toMeasure (E i) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have ha' : a ∉ S := fun h ↦ (ha a h).false
    have h1 : MeasurableSet[sigmaLE M (n a) (W a)] (⋂ i ∈ S, E i) := by
      let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (n a) (W a)
      exact Finset.measurableSet_biInter _ fun i hi ↦
        Weighted.wtSigmaLE_mono M (hmn i a (ha i hi)) (hUW i a (ha i hi)) _ (hE i)
    have h2 : MeasurableSet[Root.sigmaGT M (n a) ⊔ sigmaLE M (n a) (U a)] (E a) :=
      exmax_sigma_le M (hnm a) subset_rfl _ (le_sup_right (a := Root.sigmaGT M (m a)) _ (hE a))
    have h3 := (Indep_iff _ _ _).1 (exmax_indep_sigma M hM.2.2 (n a) (hW a) (hU a) (hdist a)) _ _ h1 h2
    rw [Finset.set_biInter_insert, Set.inter_comm, h3, Finset.prod_insert ha', ih, mul_comm]

/-- **The number of rare events along a chain.** -/
theorem measure_card_chain_le {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    {T : ℕ} {m n : Fin T → ℤ} {U W : Fin T → Set (Vec d)} (hU : ∀ i, MeasurableSet (U i))
    (hW : ∀ i, MeasurableSet (W i)) (hnm : ∀ i, n i ≤ m i) (hmn : ∀ i j, i < j → m i ≤ n j)
    (hUW : ∀ i j, i < j → U i ⊆ W j)
    (hdist : ∀ i, ∀ x ∈ W i, ∀ x' ∈ U i, √d * (3 : ℝ) ^ n i ≤ vecNorm (x - x'))
    {E : Fin T → Set (ℤ → ShellField d)} (hE : ∀ i, MeasurableSet[sigmaLE M (m i) (U i)] (E i))
    {p : ℝ≥0∞} (hp : ∀ i, M.P.toMeasure (E i) ≤ p) (r : ℕ) [∀ ω, DecidablePred fun i ↦ ω ∈ E i] :
    M.P.toMeasure {ω | r ≤ (Finset.univ.filter fun i ↦ ω ∈ E i).card} ≤ 2 ^ T * p ^ r := by
  classical
  let E' (i : Fin T) := toMeasurable M.P.toMeasure (E i)
  have he (i : Fin T) : E' i =ᵐ[M.P.toMeasure] E i :=
    (Block.nullMeasurableSet_of_sigmaLE M (hE i)).toMeasurable_ae_eq
  have hE' (i : Fin T) : MeasurableSet (E' i) := measurableSet_toMeasurable _ _
  have hind : iIndepSet E' M.P.toMeasure := by
    refine (iIndepSet_iff_meas_biInter hE').2 fun S ↦ ?_
    simp only [E', measure_toMeasurable]
    rw [← measure_biInter_chain M hM hU hW hnm hmn hUW hdist hE S]
    have h : ∀ᵐ ω ∂M.P.toMeasure, ∀ i, (ω ∈ E' i ↔ ω ∈ E i) := ae_all_iff.2 fun i ↦ (he i).mem_iff
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [h] with ω hω
    simp only [Set.mem_iInter, E'] at hω ⊢
    exact forall₂_congr fun i _ ↦ hω i
  have h := QuenchedIntermittency.qilowB_failure_count hE' hind
    (fun i ↦ (measure_toMeasurable _).trans_le (hp i)) r
  rw [Fintype.card_fin] at h
  refine (measure_mono fun ω hω ↦ ?_).trans h
  refine le_trans (α := ℕ) hω (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, subset_toMeasurable _ _ hi.2⟩

end ScalarMultifractal.Thin.Trees
