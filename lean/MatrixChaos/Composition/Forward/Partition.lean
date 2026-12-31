module

public import MatrixChaos.Composition.L2.Limit

/-! # Splitting forward Euler partitions

Concatenating two partitions at their common endpoint preserves the endpoints
and takes the maximum of the two meshes.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace MatrixChaos

theorem IsFlowPartition.mem_Icc {r t u : ℝ≥0} {π : List ℝ≥0}
    (hπ : IsFlowPartition r t π) (hu : u ∈ π) : u ∈ Icc r t := by
  constructor
  · have hs := hπ.2.2
    rw [← List.cons_head?_tail hπ.1] at hs hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [le_rfl, (List.pairwise_cons.1 hs).1 _ hu]
  · have hs := hπ.2.2
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
    rcases List.mem_append.1 hu with hu | hu
    exacts [(List.pairwise_append.1 hs).2.2 _ hu _ (by simp), (List.mem_singleton.1 hu).le]

theorem IsFlowPartition.split_append {r s t : ℝ≥0} {π ρ : List ℝ≥0}
    (hπ : IsFlowPartition r s π) (hρ : IsFlowPartition s t ρ) :
    IsFlowPartition r t (π ++ ρ.tail) := by
  refine ⟨by rw [List.head?_append, hπ.1, Option.some_or], ?_, List.pairwise_append.2 ⟨hπ.2.2, hρ.2.2.tail, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
    rw [List.append_assoc, List.singleton_append, List.cons_head?_tail hρ.1]
    rw [List.getLast?_append, hρ.2.1, Option.some_or]
  · exact fun a ha b hb => (hπ.mem_Icc ha).2.trans (hρ.mem_Icc (List.mem_of_mem_tail hb)).1

theorem flowPartition_mesh_split_append {r s t : ℝ≥0} {π ρ : List ℝ≥0}
    (hπ : IsFlowPartition r s π) (hρ : IsFlowPartition s t ρ) :
    mesh (π ++ ρ.tail) = max (mesh π) (mesh ρ) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  rw [List.append_assoc, List.singleton_append, mesh_append_cons, List.cons_head?_tail hρ.1]

theorem flowPartition_tendsto_mesh_split_append {r s t : ℝ≥0} {π ρ : ℕ → List ℝ≥0}
    (hπ : ∀ n, IsFlowPartition r s (π n)) (hρ : ∀ n, IsFlowPartition s t (ρ n))
    (hπ₀ : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0))
    (hρ₀ : Tendsto (fun n => (mesh (ρ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (mesh (π n ++ (ρ n).tail) : ℝ)) atTop (𝓝 0) := by
  simpa only [max_self] using (hπ₀.max hρ₀).congr
    (fun n => by rw [flowPartition_mesh_split_append (hπ n) (hρ n), NNReal.coe_max])

end MatrixChaos
