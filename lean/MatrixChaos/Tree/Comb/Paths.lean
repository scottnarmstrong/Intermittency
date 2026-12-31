module

public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
import Mathlib.Data.Finset.Max

/-! # Common initial segments of rooted tree paths -/

public section

namespace MatrixChaos.RootedMetricTree

open SimpleGraph Classical

variable {m : ℕ} (T : RootedMetricTree m)

/-- The chosen root walk is a simple path. -/
theorem path_isPath (v : T.V) : (T.path v).IsPath :=
  (T.isTree.existsUnique_path T.root v).exists.choose_spec

/-- A simple path from the root is the chosen root path. -/
theorem path_eq_of_isPath {v : T.V} {p : T.G.Walk T.root v} (hp : p.IsPath) :
    T.path v = p :=
  (T.isTree.existsUnique_path T.root v).unique (T.path_isPath v) hp

/-- The path to a vertex on a root path is its initial segment ending there. -/
theorem path_eq_takeUntil {v a : T.V} (ha : a ∈ (T.path v).support) :
    T.path a = (T.path v).takeUntil a ha :=
  T.path_eq_of_isPath ((T.path_isPath v).takeUntil ha)

private theorem getVert_path_of_mem_support {v a : T.V} (ha : a ∈ (T.path v).support) :
    (T.path v).getVert (T.path a).length = a := by
  rw [T.path_eq_takeUntil ha]
  exact (T.path v).getVert_length_takeUntil ha

/-- The root path to an earlier vertex is an initial segment of the path to a later one. -/
theorem mem_support_path_of_length_le {u a b : T.V}
    (ha : a ∈ (T.path u).support) (hb : b ∈ (T.path u).support)
    (hab : (T.path a).length ≤ (T.path b).length) : a ∈ (T.path b).support := by
  have heq : (T.path b).getVert (T.path a).length = a := by
    conv_lhs => rw [T.path_eq_takeUntil hb]
    exact ((T.path u).getVert_takeUntil hb (by rwa [← T.path_eq_takeUntil hb])).trans
      (T.getVert_path_of_mem_support ha)
  exact heq ▸ (T.path b).getVert_mem_support _

/-- Every edge on a root path to an ancestor also lies on the longer path. -/
theorem prec_of_mem_support_path {u a : T.V} {e : Sym2 T.V}
    (ha : a ∈ (T.path u).support) (he : T.Prec e a) : T.Prec e u := by
  change e ∈ (T.path a).edges at he
  rw [T.path_eq_takeUntil ha] at he
  exact (T.path u).edges_takeUntil_subset_edges ha he

/-- Two root paths share exactly the vertices and edges of the path to a common ancestor. -/
theorem exists_commonAncestor (u v : T.V) :
    ∃ a : T.V,
      (∀ b : T.V, b ∈ (T.path a).support ↔ b ∈ (T.path u).support ∧ b ∈ (T.path v).support) ∧
      (∀ e : Sym2 T.V, T.Prec e a ↔ T.Prec e u ∧ T.Prec e v) := by
  classical
  let common := (T.path u).support.toFinset ∩ (T.path v).support.toFinset
  have hroot : T.root ∈ common := by simp [common]
  obtain ⟨a, ha, hmax⟩ :=
    common.exists_max_image (fun b => (T.path b).length) ⟨T.root, hroot⟩
  have hm : ∀ {b : T.V}, b ∈ common ↔ b ∈ (T.path u).support ∧ b ∈ (T.path v).support := by
    simp [common]
  obtain ⟨hau, hav⟩ := hm.mp ha
  have hsupport (b : T.V) :
      b ∈ (T.path a).support ↔ b ∈ (T.path u).support ∧ b ∈ (T.path v).support := by
    constructor
    · rw [T.path_eq_takeUntil hau]
      intro hb
      exact ⟨(T.path u).support_takeUntil_subset_support hau hb,
        (T.path v).support_takeUntil_subset_support hav (by rwa [← T.path_eq_takeUntil hau,
          T.path_eq_takeUntil hav] at hb)⟩
    · intro hb
      exact T.mem_support_path_of_length_le hb.1 hau (hmax _ (hm.mpr hb))
  refine ⟨a, hsupport, fun e => ?_⟩
  constructor
  · intro he
    exact ⟨T.prec_of_mem_support_path hau he, T.prec_of_mem_support_path hav he⟩
  · rintro ⟨heu, hev⟩
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨n, hn, he⟩ := (T.path u).mk_mem_edges_iff_exists.mp heu
      let w := (T.path u).getVert (n + 1)
      have hwu : w ∈ (T.path u).support := (T.path u).getVert_mem_support _
      have hwv : w ∈ (T.path v).support :=
        Walk.mem_support_of_mem_edges hev (he ▸ Sym2.mem_mk_right _ _)
      have hwa := (hsupport w).mpr ⟨hwu, hwv⟩
      have hlen : (T.path w).length = n + 1 := by
        apply (T.path_isPath u).getVert_injOn
        · exact T.path_eq_takeUntil hwu ▸ (T.path u).length_takeUntil_le_length hwu
        · exact hn
        · exact T.getVert_path_of_mem_support hwu
      apply T.prec_of_mem_support_path hwa
      change s(x, y) ∈ (T.path w).edges
      rw [T.path_eq_takeUntil hwu]
      apply (Walk.mk_mem_edges_iff_exists _).mpr
      have hl : ((T.path u).takeUntil w hwu).length = n + 1 :=
        T.path_eq_takeUntil hwu ▸ hlen
      refine ⟨n, by rw [hl]; omega, ?_⟩
      rw [(T.path u).getVert_takeUntil hwu (by rw [hl]; omega),
        (T.path u).getVert_takeUntil hwu (by rw [hl])]
      exact he

end MatrixChaos.RootedMetricTree
