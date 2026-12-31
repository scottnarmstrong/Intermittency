module

public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData
import MatrixChaos.Frozen.RootedMetricTree_isTreeData

/-! # The class trees (Step 4 of Lemma 9.2, `06:70-72`)

A sub-configuration of the marks of a tree `T`, with all branch heights shifted by `ls ≤ λ_ij`, is again the
heights and branch heights of a tree (`T_𝔠`, marked tree of the marks `v_i`, `i ∈ 𝔠`, with the numbers
`λ_ij - λ_*`). The edge families `Ξ_𝔠` are given by `MatrixChaos.exists_isEdgeFamily`. -/

public section

namespace IntermittentField

theorem gnsplit_exists_classTree {k j : ℕ} (T : MatrixChaos.RootedMetricTree k) (f : Fin j → Fin k) {ls : ℝ}
    (hls : ∀ a b, ls ≤ T.branchHeight (f a) (f b)) :
    ∃ T' : MatrixChaos.RootedMetricTree j, T'.height = (fun a ↦ T.branchHeight (f a) (f a) - ls) ∧
      T'.branchHeight = fun a b ↦ T.branchHeight (f a) (f b) - ls := by
  refine MatrixChaos.exists_rootedMetricTree_of_isTreeData (lam := fun a ↦ T.branchHeight (f a) (f a) - ls)
    (lam₂ := fun a b ↦ T.branchHeight (f a) (f b) - ls) fun a b c ↦ ?_
  obtain ⟨-, -, h2, h3, h4⟩ := T.isTreeData (f a) (f b) (f c)
  have h5 : T.branchHeight (f a) (f a) = T.height (f a) := (T.isTreeData (f a) (f a) (f a)).1
  have h6 : T.branchHeight (f b) (f b) = T.height (f b) := (T.isTreeData (f b) (f b) (f b)).1
  refine ⟨rfl, by simp only [sub_nonneg]; exact hls a b, by simp only [h2], ?_, ?_⟩
  · refine le_min ?_ ?_ <;> simp only <;> linarith [min_le_left (T.height (f a)) (T.height (f b)),
      min_le_right (T.height (f a)) (T.height (f b))]
  · simp only [min_sub_sub_right]
    linarith

end IntermittentField
