module

public import MatrixChaos.Common.Euler.Defs.Partition
public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.L2.Refinement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # `L^q` convergence of the Euler compositions of a flow driver

For multipliers `b a a' = κ τ`, `τ ∈ [a, a']`, with `κ` continuous: refining a partition `π` of
`[s, t]` moves `φ^π(x)` by at most `C (mesh π + η²)^{q/2}` in `q`-th moment, where `η` bounds the
oscillation of `κ` at scale `mesh π`; consequently one random vector is the `L^q` limit of
`φ^π(x)`, for every `q`, along every sequence of partitions whose mesh tends to zero, with the same
rate (`sections/07-pf-composition.tex:3`; `sections/01-statements.tex:221`).

A partition of `[s, t]` is here a nondecreasing list from `s` to `t` (`IsFlowPartition`): repeated
times give identity steps, so that the grids `gridOn s s N` are included.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

/-- A partition of `[s, t]` with possibly repeated times. -/
@[expose] def IsFlowPartition (s t : ℝ≥0) (π : List ℝ≥0) : Prop :=
  π.head? = some s ∧ π.getLast? = some t ∧ π.Pairwise (· ≤ ·)

/-- The uniform grids are partitions. -/
theorem isFlowPartition_gridOn {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ} (hN : 0 < N) :
    IsFlowPartition s t (gridOn s t N) := by
  refine ⟨?_, ?_, pairwise_gridOn s t N⟩
  · simp [gridOn, List.range_succ_eq_map]
    rfl
  · have hN' : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp [gridOn, List.range_succ, mul_div_cancel_left₀ _ hN', add_tsub_cancel_of_le hst]
    rfl

/-- The mesh of the uniform grids tends to zero. -/
theorem tendsto_mesh_gridOn {ι : Type*} {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop)
    (s t : ℝ≥0) : Tendsto (fun n => (mesh (gridOn s t (N n)) : ℝ)) l (𝓝 0) := by
  refine ((tendsto_const_div_atTop_nhds_zero_nat ((t - s : ℝ≥0) : ℝ)).comp hN).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  rw [Function.comp_apply, gridOn_eq_map_uniformPartition, mesh_map_add,
    mesh_uniformPartition _ hn, NNReal.coe_div, NNReal.coe_natCast]

private theorem flowPartition_getD_lt {π : List ℝ≥0} {i : ℕ} (hi : i < π.length) (t : ℝ≥0) :
    π.getD i t = π[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem flowPartition_getD_ge {π : List ℝ≥0} {i : ℕ} (hi : π.length ≤ i) (t : ℝ≥0) :
    π.getD i t = t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem flowPartition_mem_Icc {s t u : ℝ≥0} {π : List ℝ≥0} (h : IsFlowPartition s t π)
    (hu : u ∈ π) : u ∈ Set.Icc s t := by
  constructor
  · have hsort := h.2.2
    rw [← List.cons_head?_tail h.1] at hsort hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [le_rfl, (List.pairwise_cons.1 hsort).1 u hu]
  · obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h.2.1
    rcases List.mem_append.1 hu with hu | hu
    exacts [(List.pairwise_append.1 h.2.2).2.2 u hu t (by simp), (List.mem_singleton.1 hu).le]

/-- The times of a partition, as a monotone sequence which stays at `t` at the end. -/
private theorem flowPartition_times {s t : ℝ≥0} {π : List ℝ≥0} (h : IsFlowPartition s t π) :
    Monotone (fun i => π.getD i t) ∧ π.getD 0 t = s ∧
      (∀ i, π.getD i t ∈ Set.Icc s t) ∧
      π = (List.range (π.length - 1 + 1)).map fun i => π.getD i t := by
  have hs : s ∈ π := List.mem_of_head? h.1
  have hst : s ≤ t := (flowPartition_mem_Icc h hs).2
  have hlen : 0 < π.length := List.length_pos_of_mem hs
  have hmem : ∀ i, π.getD i t ∈ Set.Icc s t := fun i => by
    rcases lt_or_ge i π.length with hi | hi
    · rw [flowPartition_getD_lt hi]
      exact flowPartition_mem_Icc h (List.getElem_mem hi)
    · rw [flowPartition_getD_ge hi]
      exact ⟨hst, le_rfl⟩
  refine ⟨fun i j hij => ?_, ?_, hmem, ?_⟩
  · rcases lt_or_ge j π.length with hj | hj
    · have hi : i < π.length := hij.trans_lt hj
      simp only [flowPartition_getD_lt hi, flowPartition_getD_lt hj]
      rcases hij.eq_or_lt with rfl | hlt
      exacts [le_rfl, List.pairwise_iff_getElem.1 h.2.2 i j hi hj hlt]
    · exact (hmem i).2.trans_eq (flowPartition_getD_ge hj _).symm
  · rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h.1, Option.getD_some]
  · rw [Nat.sub_add_cancel hlen]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rw [List.getElem_map, List.getElem_range, flowPartition_getD_lt]

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

/-- The composition over the first times of a sequence, one step more. -/
private theorem flowEuler_range_succ (c : ℕ → ℝ≥0) (n : ℕ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    flowEuler V b ((List.range (n + 1 + 1)).map c) ω x =
      flowStep V b (c n) (c (n + 1)) ω (flowEuler V b ((List.range (n + 1)).map c) ω x) := by
  have hlast : ((List.range (n + 1)).map c).getLast? = some (c n) := by
    rw [List.getLast?_map, List.getLast?_range]
    rfl
  rw [List.range_succ (n := n + 1), List.map_append, List.map_singleton, flowEuler_concat hlast,
    Function.comp_apply]

private theorem flowDriver_exists_mult_bound (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Set.Icc a a', b a a' = κ τ) (Λ : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a a', a ≤ a' → a' ≤ Λ → |b a a'| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := Λ)).exists_bound_of_continuousOn
    hκ.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun a a' haa' ha' => ?_⟩
  obtain ⟨τ, hτ, e⟩ := hb a a' haa'
  rw [e, ← Real.norm_eq_abs]
  exact (hB τ ⟨zero_le, hτ.2.trans ha'⟩).trans (le_max_left _ _)

variable [IsProbabilityMeasure P]

/-- The positions of the composition over a partition are in every `L^q`. -/
private theorem flowDriver_memLp_flowEuler (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Set.Icc a a', b a a' = κ τ) {q : ℕ} (hq : 2 ≤ q) {s t : ℝ≥0}
    (hs : s₀ ≤ s) (ht : t ≤ Λ) {π : List ℝ≥0} (hπ : IsFlowPartition s t π)
    (x : EuclideanSpace ℝ (Fin d)) : MemLp (fun ω => flowEuler V b π ω x) q P := by
  obtain ⟨B, hB0, hB⟩ := flowDriver_exists_mult_bound hκ hb Λ
  obtain ⟨C, -, hC⟩ := flowDriver_exists_position_sub_le h hB0 hB hq
  obtain ⟨hmono, h0, hmem, hlist⟩ := flowPartition_times hπ
  have hpos := (hC (fun i => π.getD i t)
    (fun n ω => flowEuler V b ((List.range (n + 1)).map fun i => π.getD i t) ω x) hmono
    (hs.trans (hmem 0).1) (fun n => (hmem n).2.trans ht) measurable_const
    (fun n ω => flowEuler_range_succ _ n ω x) 0 (π.length - 1) (Nat.zero_le _)).1
  simp only [← hlist] at hpos
  have hx : ∀ ω, flowEuler V b ((List.range (0 + 1)).map fun i => π.getD i t) ω x = x :=
    fun _ => rfl
  simp only [hx] at hpos
  have := hpos.add (memLp_const (μ := P) (p := (q : ℝ≥0∞)) x)
  exact this.ae_eq (ae_of_all _ fun ω => sub_add_cancel _ _)

/-- **Refinement estimate.** Refining a partition `π` of `[s, t]` moves the composition by at most
`C (mesh π + η²)^{q/2}` in `q`-th moment, where `η` bounds the oscillation of `κ` at the scale
`mesh π`. The constant does not depend on `s`, `t`, the partitions or the point. -/
theorem flowDriver_sq_sub_le (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Set.Icc a a', b a a' = κ τ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ≥0) (π π' : List ℝ≥0), s₀ ≤ s → t ≤ Λ → IsFlowPartition s t π →
      IsFlowPartition s t π' → (∀ u ∈ π, u ∈ π') → ∀ η : ℝ,
      (∀ u ≤ Λ, ∀ v ≤ Λ, dist u v ≤ mesh π → |κ u - κ v| ≤ η) → ∀ x : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => flowEuler V b π ω x - flowEuler V b π' ω x) q P ∧
        ∫ ω, ‖flowEuler V b π ω x - flowEuler V b π' ω x‖ ^ q ∂P ≤
          C * ((mesh π : ℝ) + η ^ 2) ^ ((q : ℝ) / 2) := by
  obtain ⟨B, hB0, hB⟩ := flowDriver_exists_mult_bound hκ hb Λ
  obtain ⟨C, hC0, hC⟩ := flowDriver_exists_subsequence_le h hB0 hB hq
  refine ⟨C, hC0, fun s t π π' hs ht hπ hπ' href η hη x => ?_⟩
  obtain ⟨hmono, h0, hmem, hlist⟩ := flowPartition_times hπ'
  obtain ⟨hcmono, hc0, hcmem, hclist⟩ := flowPartition_times hπ
  set f : ℕ → ℝ≥0 := fun i => π'.getD i t with hf
  set c : ℕ → ℝ≥0 := fun i => π.getD i t with hc
  set Y := fun n (ω : Ω) => flowEuler V b ((List.range (n + 1)).map f) ω x with hY
  set W := fun n (ω : Ω) => flowEuler V b ((List.range (n + 1)).map c) ω x with hW
  have hYs : ∀ n ω, Y (n + 1) ω = flowStep V b (f n) (f (n + 1)) ω (Y n ω) :=
    fun n ω => flowEuler_range_succ f n ω x
  -- the coarse times among the fine ones
  have hcπ' : ∀ k, c k ∈ π' := fun k => by
    rcases lt_or_ge k π.length with hk | hk
    · simp only [hc, flowPartition_getD_lt hk]
      exact href _ (List.getElem_mem hk)
    · simp only [hc, flowPartition_getD_ge hk]
      exact List.mem_of_getLast? hπ'.2.1
  set σ : ℕ → ℕ := fun k => π'.idxOf (c k) with hσ
  have hσlt : ∀ k, σ k < π'.length := fun k => List.idxOf_lt_length_of_mem (hcπ' k)
  have hfσ : ∀ k, f (σ k) = c k := fun k => by
    simp only [hf, hσ]
    rw [flowPartition_getD_lt (hσlt k), List.getElem_idxOf]
  have hσmono : Monotone σ := fun i j hij => by
    by_contra hlt
    rw [not_le] at hlt
    have h₁ := hmono hlt.le
    change f (σ j) ≤ f (σ i) at h₁
    rw [hfσ, hfσ] at h₁
    have : c i = c j := le_antisymm (hcmono hij) h₁
    simp only [hσ, this, lt_self_iff_false] at hlt
  have hσ0 : σ 0 = 0 := by
    simp only [hσ, show c 0 = s from hc0]
    rw [← List.cons_head?_tail hπ'.1, List.idxOf_cons_self]
  set N := π.length - 1 with hN
  have hcN : c N = t := by
    have hlen : 0 < π.length := List.length_pos_of_mem (List.mem_of_head? hπ.1)
    have hlast := hπ.2.1
    rw [List.getLast?_eq_getElem?, ← hN] at hlast
    simp only [hc, List.getD_eq_getElem?_getD, hlast, Option.getD_some]
  -- after the first occurrence of `t` the fine composition does not move
  have hstay : ∀ n, σ N ≤ n → Y n = Y (σ N) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have ht' : ∀ m, σ N ≤ m → f m = t := fun m hm => by
        refine le_antisymm (hmem m).2 ?_
        have h₁ := hmono hm
        change f (σ N) ≤ f m at h₁
        rwa [hfσ, hcN] at h₁
      funext ω
      rw [hYs, ht' n hn, ht' (n + 1) (hn.trans n.le_succ), ← ih]
      simp [flowStep]
  have hfine : ∀ ω, flowEuler V b π' ω x = Y (σ N) ω := fun ω => by
    have : flowEuler V b π' ω x = Y (π'.length - 1) ω := by
      simp only [hY]
      rw [← hlist]
    rw [this, hstay _ (Nat.le_sub_one_of_lt (hσlt N))]
  have hcoarse : ∀ ω, flowEuler V b π ω x = W N ω := fun ω => by
    simp only [hW]
    rw [← hclist]
  have hη0 : 0 ≤ η := by
    have := hη 0 zero_le 0 zero_le (by simp)
    simpa using this
  have hstep : ∀ k < N, c (k + 1) - c k ≤ mesh π := fun k hk => by
    have hk₁ : k + 1 < π.length := by omega
    have hk₀ : k < π.length := by omega
    refine sub_le_mesh (p := (c k, c (k + 1))) (List.mem_iff_getElem.2 ⟨k, ?_, ?_⟩)
    · simp only [List.length_zip, List.length_tail]
      omega
    · simp only [List.getElem_zip, List.getElem_tail, hc, flowPartition_getD_lt hk₀,
        flowPartition_getD_lt hk₁]
  have hstepR : ∀ k < N, (c (k + 1) : ℝ) - c k ≤ mesh π := fun k hk => by
    rw [← NNReal.coe_sub (hcmono k.le_succ)]
    exact NNReal.coe_le_coe.2 (hstep k hk)
  have key := hC f Y hmono (hs.trans (hmem 0).1) (fun n => (hmem n).2.trans ht)
    measurable_const hYs σ W hσmono (by rw [hσ0]; rfl)
    (fun k ω => by
      rw [hfσ, hfσ]
      exact flowEuler_range_succ c k ω x)
    N (mesh π) η (NNReal.coe_nonneg _) hη0
    (fun k hk => by
      rw [hfσ, hfσ]
      exact hstepR k hk)
    (fun k hk i hi hi' => by
      rw [hfσ, hfσ]
      have h₁ : c k ≤ f i := (hfσ k).symm.trans_le (hmono hi)
      have h₂ : f (i + 1) ≤ c (k + 1) := (hmono (Nat.succ_le_of_lt hi')).trans_eq (hfσ (k + 1))
      have h₃ : f i ≤ f (i + 1) := hmono i.le_succ
      obtain ⟨u, hu, eu⟩ := hb _ _ h₃
      obtain ⟨v, hv, ev⟩ := hb _ _ (hcmono k.le_succ)
      have huI : u ∈ Set.Icc (c k) (c (k + 1)) := ⟨h₁.trans hu.1, hu.2.trans h₂⟩
      have hcΛ : c (k + 1) ≤ Λ := (hcmem _).2.trans ht
      rw [eu, ev]
      refine hη u (huI.2.trans hcΛ) v (hv.2.trans hcΛ) ?_
      rw [NNReal.dist_eq]
      refine (abs_sub_le_iff.2 ⟨?_, ?_⟩).trans (hstepR k hk)
      · exact sub_le_sub (NNReal.coe_le_coe.2 huI.2) (NNReal.coe_le_coe.2 hv.1)
      · exact sub_le_sub (NNReal.coe_le_coe.2 hv.2) (NNReal.coe_le_coe.2 huI.1))
  have hswap : ∀ ω, ‖flowEuler V b π ω x - flowEuler V b π' ω x‖ = ‖Y (σ N) ω - W N ω‖ :=
    fun ω => by rw [hfine, hcoarse, norm_sub_rev]
  refine ⟨?_, by simpa only [hswap] using key.2⟩
  have e : (fun ω => flowEuler V b π ω x - flowEuler V b π' ω x) =
      -fun ω => Y (σ N) ω - W N ω :=
    funext fun ω => by rw [Pi.neg_apply, neg_sub, hfine, hcoarse]
  exact e ▸ key.1.neg

/-- Two arbitrary partitions of `[s, t]`, in `L^q` norm: compare both with their union. -/
private theorem flowDriver_eLpNorm_sub_le (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Set.Icc a a', b a a' = κ τ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ≥0) (π ρ : List ℝ≥0), s₀ ≤ s → t ≤ Λ → IsFlowPartition s t π →
      IsFlowPartition s t ρ → ∀ η η' : ℝ,
      (∀ u ≤ Λ, ∀ v ≤ Λ, dist u v ≤ mesh π → |κ u - κ v| ≤ η) →
      (∀ u ≤ Λ, ∀ v ≤ Λ, dist u v ≤ mesh ρ → |κ u - κ v| ≤ η') → ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => flowEuler V b π ω x - flowEuler V b ρ ω x) q P ≤
        ENNReal.ofReal (C * (Real.sqrt (mesh π + η ^ 2) + Real.sqrt (mesh ρ + η' ^ 2))) := by
  have hq0 : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq0
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨C, hC0, hC⟩ := flowDriver_sq_sub_le h hκ hb hq
  refine ⟨C ^ (q : ℝ)⁻¹, Real.rpow_nonneg hC0 _,
    fun s t π ρ hs ht hπ hρ η η' hη hη' x => ?_⟩
  set τ := (π ++ ρ).mergeSort with hτ
  have hτmem : ∀ u, u ∈ τ ↔ u ∈ π ∨ u ∈ ρ := fun u => by
    rw [hτ, List.mem_mergeSort, List.mem_append]
  have hτsort : τ.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hτI : ∀ u ∈ τ, u ∈ Set.Icc s t := fun u hu =>
    ((hτmem u).1 hu).elim (flowPartition_mem_Icc hπ) (flowPartition_mem_Icc hρ)
  have hτs : s ∈ τ := (hτmem s).2 (.inl (List.mem_of_head? hπ.1))
  have hτt : t ∈ τ := (hτmem t).2 (.inl (List.mem_of_getLast? hπ.2.1))
  have hτP : IsFlowPartition s t τ := by
    refine ⟨?_, ?_, hτsort⟩
    · revert hτsort hτI hτs
      cases τ with
      | nil => simp
      | cons a l =>
        intro hsort hI hs'
        have has : a ≤ s := by
          rcases List.mem_cons.1 hs' with rfl | hs'
          exacts [le_rfl, (List.pairwise_cons.1 hsort).1 s hs']
        rw [List.head?_cons, le_antisymm has (hI a (by simp)).1]
    · revert hτsort hτI hτt
      induction τ using List.reverseRecOn with
      | nil => simp
      | append_singleton l a _ =>
        intro hsort hI ht'
        have hta : t ≤ a := by
          rcases List.mem_append.1 ht' with ht' | ht'
          exacts [(List.pairwise_append.1 hsort).2.2 t ht' a (by simp),
            (List.mem_singleton.1 ht').le]
        rw [List.getLast?_concat, le_antisymm (hI a (by simp)).2 hta]
  have one : ∀ (ν : List ℝ≥0), IsFlowPartition s t ν → (∀ u ∈ ν, u ∈ τ) → ∀ e : ℝ,
      (∀ u ≤ Λ, ∀ v ≤ Λ, dist u v ≤ mesh ν → |κ u - κ v| ≤ e) →
      eLpNorm (fun ω => flowEuler V b ν ω x - flowEuler V b τ ω x) q P ≤
        ENNReal.ofReal (C ^ (q : ℝ)⁻¹ * Real.sqrt (mesh ν + e ^ 2)) := fun ν hν href e he => by
    have key := hC s t ν τ hs ht hν hτP href e he x
    have hr : 0 ≤ (mesh ν : ℝ) + e ^ 2 := add_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
    rw [key.1.eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.2 hq0) (ENNReal.natCast_ne_top q)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast (‖_‖)]
    have h0 : 0 ≤ ∫ ω, ‖flowEuler V b ν ω x - flowEuler V b τ ω x‖ ^ q ∂P :=
      integral_nonneg fun ω => pow_nonneg (norm_nonneg _) _
    refine (Real.rpow_le_rpow h0 key.2 (by positivity)).trans_eq ?_
    have he' : (q : ℝ) / 2 * (q : ℝ)⁻¹ = 1 / 2 := by field_simp
    rw [Real.mul_rpow hC0 (Real.rpow_nonneg hr _), ← Real.rpow_mul hr, he', ← Real.sqrt_eq_rpow]
  have hm := fun ν (hν : IsFlowPartition s t ν) =>
    (flowDriver_memLp_flowEuler h hκ hb hq hs ht hν x).aestronglyMeasurable
  have e : (fun ω => flowEuler V b π ω x - flowEuler V b ρ ω x) =
      (fun ω => flowEuler V b π ω x - flowEuler V b τ ω x) -
        fun ω => flowEuler V b ρ ω x - flowEuler V b τ ω x :=
    funext fun ω => (sub_sub_sub_cancel_right _ _ _).symm
  rw [e, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (eLpNorm_sub_le h1q).trans
    (add_le_add (one π hπ (fun u hu => (hτmem u).2 (.inl hu)) η hη)
      (one ρ hρ (fun u hu => (hτmem u).2 (.inr hu)) η' hη'))

/-- Along meshes tending to zero the rate `√(mesh + η²)` can be made arbitrarily small. -/
private theorem flowDriver_eventually_rate (hκ : Continuous κ) (Λ : ℝ≥0) {ι : Type*}
    {l : Filter ι} {ρ : ι → List ℝ≥0} (hmesh : Tendsto (fun n => (mesh (ρ n) : ℝ)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ η : ℝ, (∀ u ≤ Λ, ∀ v ≤ Λ, dist u v ≤ mesh (ρ n) → |κ u - κ v| ≤ η) ∧
      Real.sqrt (mesh (ρ n) + η ^ 2) ≤ ε := by
  have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := Λ)).uniformContinuousOn_of_continuous
    hκ.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff_le.1 hu (ε / 2) (by positivity)
  filter_upwards [hmesh.eventually_le_const hδ,
    hmesh.eventually_le_const (show (0 : ℝ) < ε ^ 2 / 2 by positivity)] with n h₁ h₂
  refine ⟨ε / 2, fun u hu v hv huv => ?_, ?_⟩
  · rw [← Real.dist_eq]
    exact hδ' u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ (huv.trans h₁)
  · rw [Real.sqrt_le_left hε.le]
    linear_combination h₂ + (1 / 4 : ℝ) * sq_nonneg ε

private theorem flowDriver_tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞} {K : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, f n ≤ ENNReal.ofReal (K * ε)) : Tendsto f l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (K * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ENNReal.ofReal (K * ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (K * 0))) :=
      ENNReal.tendsto_ofReal (tendsto_id.const_mul K)
    rw [mul_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂⟩ := ((h0.eventually_le_const hδ).and self_mem_nhdsWithin).exists
  exact (h ε h₂).mono fun n hn => hn.trans h₁

/-- **Rate of convergence.** If `L` is the `L^q` limit of `φ^ρ(x)` along some sequence of partitions
of `[s, t]` with mesh tending to zero, then every partition `π` is within `C √(mesh π + η²)` of `L`
in `L^q`, uniformly in `s`, `t`, `x`. -/
theorem flowDriver_eLpNorm_sub_limit_le (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Set.Icc a a', b a a' = κ τ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ≥0), s₀ ≤ s → t ≤ Λ → ∀ (x : EuclideanSpace ℝ (Fin d))
      (L : Ω → EuclideanSpace ℝ (Fin d)), AEStronglyMeasurable L P →
      ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (ρ : ι → List ℝ≥0),
      (∀ᶠ n in l, IsFlowPartition s t (ρ n)) → Tendsto (fun n => (mesh (ρ n) : ℝ)) l (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun ω => flowEuler V b (ρ n) ω x - L ω) q P) l (𝓝 0) →
      ∀ π : List ℝ≥0, IsFlowPartition s t π → ∀ η : ℝ,
      (∀ u ≤ Λ, ∀ v ≤ Λ, dist u v ≤ mesh π → |κ u - κ v| ≤ η) →
      eLpNorm (fun ω => flowEuler V b π ω x - L ω) q P ≤
        ENNReal.ofReal (C * Real.sqrt (mesh π + η ^ 2)) := by
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_le h hκ hb hq
  refine ⟨C, hC0, fun s t hs ht x L hL ι l _ ρ hρ hmesh hlim π hπ η hη => ?_⟩
  have hm := fun ν (hν : IsFlowPartition s t ν) =>
    (flowDriver_memLp_flowEuler h hκ hb hq hs ht hν x).aestronglyMeasurable
  have hε : ∀ ε : ℝ, 0 < ε → eLpNorm (fun ω => flowEuler V b π ω x - L ω) q P ≤
      ENNReal.ofReal (C * (Real.sqrt (mesh π + η ^ 2) + ε)) := fun ε hε => by
    have hlim' := (tendsto_const_nhds
      (x := ENNReal.ofReal (C * (Real.sqrt (mesh π + η ^ 2) + ε)))).add hlim
    rw [add_zero] at hlim'
    refine ge_of_tendsto hlim' ?_
    filter_upwards [hρ, flowDriver_eventually_rate hκ Λ hmesh hε] with n hn ⟨η', hη', hr⟩
    have e : (fun ω => flowEuler V b π ω x - L ω) =
        (fun ω => flowEuler V b π ω x - flowEuler V b (ρ n) ω x) +
          fun ω => flowEuler V b (ρ n) ω x - L ω :=
      funext fun ω => (sub_add_sub_cancel _ _ _).symm
    rw [e]
    refine (eLpNorm_add_le h1q).trans
      (add_le_add ((hC s t π (ρ n) hs ht hπ hn η η' hη hη' x).trans ?_) le_rfl)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hC0)
  have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * (Real.sqrt (mesh π + η ^ 2) + ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (C * Real.sqrt (mesh π + η ^ 2)))) := by
    have : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * (Real.sqrt (mesh π + η ^ 2) + ε))) (𝓝 0)
        (𝓝 (ENNReal.ofReal (C * (Real.sqrt (mesh π + η ^ 2) + 0)))) :=
      ENNReal.tendsto_ofReal ((tendsto_id.const_add _).const_mul C)
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h0 (eventually_nhdsWithin_of_forall hε)

/-- **The limit.** One random vector is the `L^q` limit, for every `q ≥ 2`, of the Euler
compositions over any sequence of partitions of `[s, t]` whose mesh tends to zero. -/
theorem flowDriver_exists_limit (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Set.Icc a a', b a a' = κ τ) {s t : ℝ≥0} (hs : s₀ ≤ s)
    (hst : s ≤ t) (ht : t ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ L : Ω → EuclideanSpace ℝ (Fin d), Measurable L ∧ ∀ q : ℕ, 2 ≤ q → MemLp L q P ∧
      ∀ {ι : Type*} (l : Filter ι) (ρ : ι → List ℝ≥0), (∀ᶠ n in l, IsFlowPartition s t (ρ n)) →
        Tendsto (fun n => (mesh (ρ n) : ℝ)) l (𝓝 0) →
        Tendsto (fun n => eLpNorm (fun ω => flowEuler V b (ρ n) ω x - L ω) q P) l (𝓝 0) := by
  set ν : ℕ → List ℝ≥0 := fun n => gridOn s t (n + 1) with hνdef
  have hν : ∀ n, IsFlowPartition s t (ν n) := fun n => isFlowPartition_gridOn hst n.succ_pos
  have hνmesh : Tendsto (fun n => (mesh (ν n) : ℝ)) atTop (𝓝 0) :=
    tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  set F : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω => flowEuler V b (ν n) ω x with hF
  have hFm : ∀ (q : ℕ), 2 ≤ q → ∀ n, MemLp (F n) q P := fun q hq n =>
    flowDriver_memLp_flowEuler h hκ hb hq hs ht (hν n) x
  -- Cauchy in every `L^q`
  have hCauchy : ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      eLpNorm (F n - F m) q P ≤ ENNReal.ofReal (C * (ε + ε)) := fun q hq => by
    obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_le h hκ hb hq
    refine ⟨C, hC0, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (flowDriver_eventually_rate hκ Λ hνmesh hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    obtain ⟨η, hη, hr⟩ := hN n hn
    obtain ⟨η', hη', hr'⟩ := hN m hm
    exact (hC s t _ _ hs ht (hν n) (hν m) η η' hη hη' x).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add hr hr') hC0))
  -- the limit in `L²`, and an a.e. convergent subsequence
  obtain ⟨g, ns, hns, hae⟩ : ∃ g : Ω → EuclideanSpace ℝ (Fin d), ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => F (ns k) ω) atTop (𝓝 (g ω)) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    have h2 : ∀ n, MemLp (F n) 2 P := fun n => by exact_mod_cast hFm 2 le_rfl n
    obtain ⟨C, hC0, hC⟩ := hCauchy 2 le_rfl
    have hcau : CauchySeq fun n => (h2 n).toLp (F n) := by
      refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (1 / (n + 1) + 1 / (n + 1)))) atTop
          (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat.add
          tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C)
        simpa only [add_zero, mul_zero, ENNReal.ofReal_zero] using this
      obtain ⟨k, hk⟩ := (h0.eventually_lt_const hε).exists
      obtain ⟨N, hN⟩ := hC (1 / (k + 1)) (by positivity)
      refine ⟨N, fun n hn m hm => ?_⟩
      rw [Lp.edist_toLp_toLp]
      exact (by exact_mod_cast hN n hn m hm : eLpNorm (F n - F m) 2 P ≤ _).trans_lt hk
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
    have hmeas := tendstoInMeasure_of_tendsto_Lp hg
    obtain ⟨ns, hns, hae⟩ := (hmeas.congr_left fun n => (h2 n).coeFn_toLp).exists_seq_tendsto_ae
    exact ⟨g, ns, hns, hae⟩
  have hFa : ∀ n, AEStronglyMeasurable (F n) P := fun n => (hFm 2 le_rfl n).aestronglyMeasurable
  have hg : AEStronglyMeasurable g P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => hFa (ns k)) hae
  set L := hg.mk g
  have hLm : Measurable L := hg.stronglyMeasurable_mk.measurable
  refine ⟨L, hLm, fun q hq => ?_⟩
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  -- Fatou: convergence along the uniform grids in `L^q`
  have hνlim : Tendsto (fun n => eLpNorm (fun ω => F n ω - L ω) q P) atTop (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := hCauchy q hq
    refine flowDriver_tendsto_zero (K := 2 * C) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hC ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => F n ω - F (ns k) ω) atTop (𝓝 (F n ω - L ω)) := by
      filter_upwards [hae, hg.ae_eq_mk] with ω h₁ h₂
      change g ω = L ω at h₂
      rw [h₂] at h₁
      exact tendsto_const_nhds.sub h₁
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hFa n).sub (hFa (ns k)))
      (fun ω => F n ω - L ω) ((hFa n).sub hLm.aestronglyMeasurable) hlim).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hN n hn (ns k) (hk.trans (hns.id_le k))).trans_eq (by ring_nf)
  have hmem : MemLp L q P := by
    obtain ⟨n, hn⟩ := (hνlim.eventually_lt_const ENNReal.zero_lt_top).exists
    have hd : MemLp (fun ω => F n ω - L ω) q P := hn
    exact ((hFm q hq n).sub hd).ae_eq (ae_of_all _ fun ω => sub_sub_cancel _ _)
  refine ⟨hmem, fun l ρ hρ hmesh => ?_⟩
  obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_limit_le h hκ hb hq
  refine flowDriver_tendsto_zero (K := C) fun ε hε => ?_
  filter_upwards [hρ, flowDriver_eventually_rate hκ Λ hmesh hε] with n hn ⟨η, hη, hr⟩
  exact (hC s t hs ht x L hLm.aestronglyMeasurable atTop ν (Eventually.of_forall hν) hνmesh hνlim
    (ρ n) hn η hη).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hC0))

end MatrixChaos
