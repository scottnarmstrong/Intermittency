module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Prelim.Shared.ShellSigma
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockMeasurable

/-! # Independence of the blocks

The matrix `T_j`, the defect `|ΔT_j| + Eᵃ_j + τ_j` and the oscillation `m_j` of a block read only
the shells of `(l_j - (L + 4), l_j]`. These ranges are disjoint for the blocks of the upper bound,
so the triples of the blocks are independent, as used in `(e.ord5.holder)` and in Step 5f(b), (f) of
Section 11 (`sections/12-order.tex:227–260`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- A measurable function which reads only the shells of `S` is measurable for the σ-algebra of
these shells. -/
theorem measurable_shellsSigma_of_reads {E : Type*} [MeasurableSpace E] {S : Set ℤ}
    {X : (ℤ → ShellField d) → E} (hX : Measurable X)
    (h : ∀ ω ω' : ℤ → ShellField d, (∀ k ∈ S, ω k = ω' k) → X ω = X ω') :
    Measurable[shellsSigma d S] X := by
  classical
  rcases isEmpty_or_nonempty (ℤ → ShellField d) with hE | ⟨⟨ω₀⟩⟩
  · exact fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty (X ⁻¹' s)]
      exact @MeasurableSet.empty _ (shellsSigma d S)
  let R (ω : ℤ → ShellField d) (k : ℤ) : ShellField d := if k ∈ S then ω k else ω₀ k
  have hR : @Measurable _ _ (shellsSigma d S) _ R := by
    refine @Measurable.of_eval _ _ _ (shellsSigma d S) _ R fun k ↦ ?_
    by_cases hk : k ∈ S
    · simp only [R, hk, ite_true]
      exact measurable_iff_comap_le.2 (comap_le_shellsSigma hk)
    · simp only [R, hk, ite_false]
      exact @measurable_const _ _ _ (shellsSigma d S) _
  have e : X = X ∘ R := funext fun ω ↦ h _ _ fun k hk ↦ by simp only [R, hk, ite_true]
  rw [e]
  exact hX.comp hR

/-- Functions of the shells of disjoint sets of scales are independent. -/
theorem iIndepFun_of_disjoint_shells (M : ABKModel d) {κ : Type*} {E : κ → Type*}
    [∀ j, MeasurableSpace (E j)] {S : κ → Set ℤ} (hS : Pairwise fun j j' ↦ Disjoint (S j) (S j'))
    {X : ∀ j, (ℤ → ShellField d) → E j} (hX : ∀ j, Measurable[shellsSigma d (S j)] (X j)) :
    iIndepFun X M.P.toMeasure := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun T ↦ ?_
  induction T using Finset.induction_on with
  | empty =>
    intro A _
    simp
  | insert a T ha ih =>
    intro A hA
    rw [Finset.prod_insert ha, Finset.set_biInter_insert,
      ← ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)]
    have hdisj : Disjoint (S a) (⋃ i ∈ T, S i) := Set.disjoint_iUnion₂_right.2 fun i hi ↦
      hS fun h ↦ ha (h ▸ hi)
    refine (Indep_iff _ _ _).1 (indep_shellsSigma M hdisj) _ _
      (hX a (hA a (Finset.mem_insert_self a T))) ?_
    refine Finset.measurableSet_biInter T fun i hi ↦ ?_
    have hle : shellsSigma d (S i) ≤ shellsSigma d (⋃ i ∈ T, S i) :=
      biSup_mono fun k hk ↦ Set.mem_biUnion hi hk
    exact hle _ (hX i (hA i (Finset.mem_insert_of_mem hi)))

variable [NeZero d]

theorem activeMatrix_congr (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) {ω ω' : ℤ → ShellField d}
    (h : ∀ k ∈ Finset.Ioc (l - (L + 4)) l, ω k = ω' k) :
    activeMatrix M L x l ω = activeMatrix M L x l ω' := by
  have e : ∑ k ∈ Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ)), oneShellStationary x (ω k) =
      ∑ k ∈ Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ)), oneShellStationary x (ω' k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.Ioc_subset_Ioc_right (by omega) hk)]
  rw [activeMatrix, activeMatrix, e]

omit [NeZero d] in
private theorem responses_congr (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    {ω ω' : ℤ → ShellField d} (h : ∀ k ∈ Finset.Ioc (l - (L + 4)) l, ω k = ω' k) :
    activeResponse M L x l ω = activeResponse M L x l ω' ∧
      bufferResponse M L x l ω = bufferResponse M L x l ω' :=
  ⟨funext fun i ↦ shellResponse_congr _ x l
      (fun k hk ↦ h k (Finset.Ioc_subset_Ioc_right (by omega) hk)) i,
    funext fun i ↦ shellResponse_congr _ x l
      (fun k hk ↦ h k (Finset.Ioc_subset_Ioc_left (by omega) hk)) i⟩

theorem blockDefect_congr (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) {ω ω' : ℤ → ShellField d}
    (h : ∀ k ∈ Finset.Ioc (l - (L + 4)) l, ω k = ω' k) :
    blockDefect M L x l ω = blockDefect M L x l ω' := by
  obtain ⟨h₁, h₂⟩ := responses_congr M L x l h
  rw [blockDefect, blockDefect, activeMatrix_congr M L x l h, h₁, h₂]

omit [NeZero d] in
theorem blockInner_congr (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) {ω ω' : ℤ → ShellField d}
    (h : ∀ k ∈ Finset.Ioc (l - (L + 4)) l, ω k = ω' k) :
    blockInner M L x l ω = blockInner M L x l ω' := by
  obtain ⟨h₁, h₂⟩ := responses_congr M L x l h
  rw [blockInner, blockInner, h₁, h₂]

/-- The triples `(T_j, |ΔT_j| + Eᵃ_j + τ_j, m_j)` of the blocks with the top scales `l₀ + j P`,
`P ≥ L + 4`, are independent. -/
theorem iIndepFun_block (M : ABKModel d) (L : ℕ) {P : ℕ} (hP : L + 4 ≤ P) (x : Vec d) (l₀ : ℤ) :
    iIndepFun (fun (j : ℕ) (ω : ℤ → ShellField d) ↦ (activeMatrix M L x (l₀ + j * P) ω,
      blockDefect M L x (l₀ + j * P) ω, blockInner M L x (l₀ + j * P) ω)) M.P.toMeasure := by
  refine iIndepFun_of_disjoint_shells M
    (S := fun j : ℕ ↦ Set.Ioc (l₀ + j * P - (L + 4)) (l₀ + j * P)) ?_ fun j ↦ ?_
  · have key {j j' : ℕ} (h : j < j') : Disjoint (Set.Ioc (l₀ + j * P - (L + 4)) (l₀ + j * P))
        (Set.Ioc (l₀ + j' * P - (L + 4)) (l₀ + j' * P)) := by
      refine Set.disjoint_left.2 fun k hk hk' ↦ ?_
      have h₁ : ((j : ℤ) + 1) * P ≤ j' * P :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Int.natCast_nonneg P)
      have h₂ := hk.2
      have h₃ := hk'.1
      have h₄ : (L : ℤ) + 4 ≤ P := by exact_mod_cast hP
      linarith only [h₁, h₂, h₃, h₄]
    intro j j' hjj
    rcases lt_or_gt_of_ne hjj with h | h
    · exact key h
    · exact (key h).symm
  · refine measurable_shellsSigma_of_reads ((measurable_activeMatrix M L x _).prodMk
      ((measurable_blockDefect M L x _).prodMk (measurable_blockInner M L x _))) fun ω ω' h ↦ ?_
    have h' : ∀ k ∈ Finset.Ioc (l₀ + j * P - (L + 4)) (l₀ + j * P), ω k = ω' k :=
      fun k hk ↦ h k (Finset.mem_Ioc.1 hk)
    rw [activeMatrix_congr M L x _ h', blockDefect_congr M L x _ h', blockInner_congr M L x _ h']

end QuenchedIntermittency.OrderBlock
