module

public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.IsTreeData
import MatrixChaos.Tree.Comb.Parent
import MatrixChaos.Tree.Comb.Paths
import Mathlib.Data.Finset.Sort

/-! Proof of `MatrixChaos.exists_rootedMetricTree_of_isTreeData`: (e.tree.data) heights and branch heights are those
of a rooted metric tree, built by subdividing all root paths at the same finite set of heights. At each height, marks
whose paths have not yet split represent the same vertex; the next lower height defines the parent, and including zero
in the height set allows zero-length root edges and an empty mark list. -/

/-!
We subdivide all root paths at the same finite set of heights. At each height, marks whose
paths have yet to split represent the same vertex. The next lower height defines its parent.
Including zero in the height set permits zero-length root edges and handles an empty mark list.
-/

public section

namespace MatrixChaos.Provider

open SimpleGraph Classical

noncomputable section

private def levels {m : ℕ} (lam₂ : Fin m → Fin m → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image fun ij : Fin m × Fin m => lam₂ ij.1 ij.2)

private def levelOrder {m : ℕ} (lam₂ : Fin m → Fin m → ℝ) :
    Fin (levels lam₂).card ≃o levels lam₂ :=
  (levels lam₂).orderIsoOfFin rfl

private def level {m : ℕ} (lam₂ : Fin m → Fin m → ℝ) (k : Fin (levels lam₂).card) : ℝ :=
  levelOrder lam₂ k

private theorem level_mono {m : ℕ} (lam₂ : Fin m → Fin m → ℝ) :
    Monotone (level lam₂) :=
  fun _ _ hle => (levelOrder lam₂).monotone hle

private theorem level_le_iff {m : ℕ} (lam₂ : Fin m → Fin m → ℝ)
    {k l : Fin (levels lam₂).card} : level lam₂ k ≤ level lam₂ l ↔ k ≤ l :=
  (levelOrder lam₂).le_iff_le

private def levelIndex {m : ℕ} (lam₂ : Fin m → Fin m → ℝ) (i j : Fin m) :
    Fin (levels lam₂).card :=
  (levelOrder lam₂).symm ⟨lam₂ i j,
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)⟩

private theorem level_levelIndex {m : ℕ} (lam₂ : Fin m → Fin m → ℝ) (i j : Fin m) :
    level lam₂ (levelIndex lam₂ i j) = lam₂ i j :=
  congrArg Subtype.val ((levelOrder lam₂).apply_symm_apply _)

variable {m : ℕ} {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : IsTreeData lam lam₂)

include h in
private theorem level_nonneg (k : Fin (levels lam₂).card) : 0 ≤ level lam₂ k := by
  have hk := (levelOrder lam₂ k).property
  rcases Finset.mem_insert.mp hk with hz | hm
  · exact hz.ge
  · obtain ⟨⟨i, j⟩, _, heq⟩ := Finset.mem_image.mp hm
    change lam₂ i j = level lam₂ k at heq
    exact heq ▸ (h i j j).2.1

private def layerSetoid (k : Fin (levels lam₂).card) : Setoid (Fin m) where
  r i j := i = j ∨ level lam₂ k ≤ lam₂ i j
  iseqv := by
    refine ⟨fun i => Or.inl rfl, ?_, ?_⟩
    · intro i j hij
      rcases hij with rfl | hij
      · exact Or.inl rfl
      · exact Or.inr ((h i j j).2.2.1 ▸ hij)
    · intro i j l hij hjl
      rcases hij with rfl | hij
      · exact hjl
      rcases hjl with rfl | hjl
      · exact Or.inr hij
      · exact Or.inr ((le_min hij hjl).trans (h i j l).2.2.2.2)

private abbrev LayerVertex := Σ k, Quotient (layerSetoid h k)
private abbrev LayerTreeVertex := Option (LayerVertex h)

private def levelNode (k : Fin (levels lam₂).card) (i : Fin m) : LayerVertex h :=
  ⟨k, Quotient.mk (layerSetoid h k) i⟩

private abbrev levelVertex (k : Fin (levels lam₂).card) (i : Fin m) : LayerTreeVertex h :=
  some (levelNode h k i)

private theorem levelVertex_eq_iff (k : Fin (levels lam₂).card) (i j : Fin m) :
    levelVertex h k i = levelVertex h k j ↔ i = j ∨ level lam₂ k ≤ lam₂ i j := by
  simp only [levelVertex, levelNode, Option.some.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq]
  exact Quotient.eq

private def prevLevel (k : Fin (levels lam₂).card) : Fin (levels lam₂).card :=
  ⟨k.val - 1, by omega⟩

private theorem prevLevel_lt (k : Fin (levels lam₂).card) (hk : k.val ≠ 0) :
    prevLevel k < k := by
  change k.val - 1 < k.val
  omega

private def layerParent : LayerVertex h → LayerTreeVertex h
  | ⟨k, q⟩ => if k.val = 0 then none else
      Quotient.lift (levelVertex h (prevLevel k)) (fun i j hij => by
        apply (levelVertex_eq_iff h _ i j).mpr
        rcases hij with heq | hij
        · exact Or.inl heq
        · exact Or.inr ((level_mono lam₂ (show prevLevel k ≤ k from Nat.sub_le ..)).trans hij)) q

private def layerRank : LayerTreeVertex h → ℕ
  | none => 0
  | some ⟨k, _⟩ => k.val + 1

private theorem layerParent_lt (w : LayerVertex h) :
    layerRank h (layerParent h w) < layerRank h (some w) := by
  obtain ⟨k, q⟩ := w
  induction q using Quotient.inductionOn with
  | h i =>
    by_cases hk : k.val = 0
    · simp [layerParent, hk, layerRank]
    · simp only [layerParent, ite_eq_right hk, Quotient.lift_mk, levelVertex, levelNode, layerRank]
      exact Nat.add_lt_add_right (prevLevel_lt k hk) 1

private def layerAltitude : LayerTreeVertex h → ℝ
  | none => 0
  | some ⟨k, _⟩ => level lam₂ k

private abbrev layerTree : RootedMetricTree m where
  V := LayerTreeVertex h
  finite := inferInstance
  G := Tree.Comb.parentGraph (layerParent h)
    (fun w he => (layerParent_lt h w).ne (congrArg (layerRank h) he))
  isTree := Tree.Comb.parentGraph_isTree _ _ (layerParent_lt h)
  root := none
  len := Sym2.lift ⟨fun u v => |layerAltitude h u - layerAltitude h v|,
    fun u v => abs_sub_comm _ _⟩
  len_nonneg := by
    intro e _
    induction e using Sym2.ind with
    | h u v => exact abs_nonneg _
  mark i := levelVertex h (levelIndex lam₂ i i) i

private theorem levelVertex_rank (k : Fin (levels lam₂).card) (i : Fin m) :
    layerRank h (levelVertex h k i) = k.val + 1 := rfl

private theorem parent_levelNode (k : Fin (levels lam₂).card) (i : Fin m) :
    layerParent h (levelNode h k i) =
      if k.val = 0 then none else levelVertex h (prevLevel k) i := rfl

private theorem layerAdj (w : LayerVertex h) :
    (layerTree h).G.Adj (layerParent h w) (some w) :=
  Tree.Comb.parentGraph_adj (hne := fun v he => (layerParent_lt h v).ne
    (congrArg (layerRank h) he)) w

private theorem layerPath_root : (layerTree h).path none = .nil :=
  (layerTree h).path_eq_of_isPath Walk.IsPath.nil

private theorem layerPath_spec (k : Fin (levels lam₂).card) (i : Fin m) :
    (layerTree h).path (levelVertex h k i) =
      ((layerTree h).path (layerParent h (levelNode h k i))).concat (layerAdj h _) ∧
    ∀ x : LayerTreeVertex h, x ∈ ((layerTree h).path (levelVertex h k i)).support ↔
      x = none ∨ ∃ l ≤ k, x = levelVertex h l i := by
  induction k using (measure Fin.val).wf.induction with
  | h k ih =>
    have hparent (x : LayerTreeVertex h) :
        x ∈ ((layerTree h).path (layerParent h (levelNode h k i))).support ↔
          x = none ∨ ∃ l < k, x = levelVertex h l i := by
      by_cases hk : k.val = 0
      · have hnot (l : Fin (levels lam₂).card) : ¬ l < k := by
          change ¬ l.val < k.val
          omega
        rw [parent_levelNode, ite_eq_left hk, layerPath_root]
        simp [hnot]
      · rw [parent_levelNode, ite_eq_right hk, (ih _ (prevLevel_lt k hk)).2]
        have hprev (l : Fin (levels lam₂).card) : l ≤ prevLevel k ↔ l < k := by
          change l.val ≤ k.val - 1 ↔ l.val < k.val
          omega
        simp only [hprev]
    have hfresh : levelVertex h k i ∉
        ((layerTree h).path (layerParent h (levelNode h k i))).support := by
      rw [hparent]
      rintro (heq | ⟨l, hl, heq⟩)
      · cases heq
      · have hr := congrArg (layerRank h) heq
        rw [levelVertex_rank, levelVertex_rank] at hr
        exact (Nat.add_lt_add_right hl 1).ne hr.symm
    have hpath := (layerTree h).path_eq_of_isPath
      (((layerTree h).path_isPath _).concat hfresh (layerAdj h (levelNode h k i)))
    refine ⟨hpath, fun x => ?_⟩
    rw [hpath, Walk.support_concat, List.mem_append,
      List.mem_singleton, hparent]
    constructor
    · rintro ((hr | ⟨l, hl, heq⟩) | heq)
      · exact Or.inl hr
      · exact Or.inr ⟨l, hl.le, heq⟩
      · exact Or.inr ⟨k, le_rfl, heq⟩
    · rintro (hr | ⟨l, hl, heq⟩)
      · exact Or.inl (Or.inl hr)
      · rcases lt_or_eq_of_le hl with hlt | rfl
        · exact Or.inl (Or.inr ⟨l, hlt, heq⟩)
        · exact Or.inr heq

private def pathWeight (v : LayerTreeVertex h) : ℝ :=
  ∑ e ∈ ((layerTree h).path v).edges.toFinset, (layerTree h).len e

private theorem pathWeight_levelVertex (k : Fin (levels lam₂).card) (i : Fin m) :
    pathWeight h (levelVertex h k i) = level lam₂ k := by
  induction k using (measure Fin.val).wf.induction with
  | h k ih =>
    let v := levelVertex h k i
    let u := layerParent h (levelNode h k i)
    let e := s(u, v)
    let p := (layerTree h).path u
    have hstep : (layerTree h).path v = p.concat (layerAdj h (levelNode h k i)) :=
      (layerPath_spec h k i).1
    have hnew : e ∉ p.edges := by
      have ht := ((layerTree h).path_isPath v).isTrail
      rw [hstep, Walk.isTrail_concat] at ht
      exact ht.2
    have hfin : (p.edges.concat e).toFinset = insert e p.edges.toFinset := by
      ext f
      simp [List.concat_eq_append]
    have hsum : pathWeight h v = pathWeight h u + (layerTree h).len e := by
      unfold pathWeight
      rw [hstep, Walk.edges_concat, hfin, Finset.sum_insert (List.mem_toFinset.not.mpr hnew),
        add_comm]
    have hparent : pathWeight h u = layerAltitude h u := by
      change pathWeight h (layerParent h (levelNode h k i)) =
        layerAltitude h (layerParent h (levelNode h k i))
      rw [parent_levelNode]
      by_cases hk : k.val = 0
      · rw [ite_eq_left hk]
        simp [pathWeight, layerPath_root, layerAltitude]
      · rw [ite_eq_right hk]
        exact ih _ (prevLevel_lt k hk)
    have hmono : layerAltitude h u ≤ level lam₂ k := by
      change layerAltitude h (layerParent h (levelNode h k i)) ≤ level lam₂ k
      rw [parent_levelNode]
      by_cases hk : k.val = 0
      · rw [ite_eq_left hk]
        exact level_nonneg h k
      · rw [ite_eq_right hk]
        exact level_mono lam₂ (prevLevel_lt k hk).le
    change pathWeight h v = _
    rw [hsum, hparent]
    change layerAltitude h u + |layerAltitude h u - level lam₂ k| = level lam₂ k
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), add_comm, sub_add_cancel]

private theorem layerPath_commonSupport (i j : Fin m) (x : LayerTreeVertex h) :
    x ∈ ((layerTree h).path (levelVertex h (levelIndex lam₂ i j) i)).support ↔
      x ∈ ((layerTree h).path ((layerTree h).mark i)).support ∧
      x ∈ ((layerTree h).path ((layerTree h).mark j)).support := by
  let r := levelIndex lam₂ i j
  let a := levelIndex lam₂ i i
  let b := levelIndex lam₂ j j
  change x ∈ ((layerTree h).path (levelVertex h r i)).support ↔
    x ∈ ((layerTree h).path (levelVertex h a i)).support ∧
    x ∈ ((layerTree h).path (levelVertex h b j)).support
  rw [(layerPath_spec h r i).2, (layerPath_spec h a i).2, (layerPath_spec h b j).2]
  have hcut : ∀ l, l ≤ r ↔ level lam₂ l ≤ lam₂ i j := by
    intro l
    rw [← level_le_iff lam₂, level_levelIndex]
  have hra : r ≤ a := by
    apply (level_le_iff lam₂).mp
    show level lam₂ (levelIndex lam₂ i j) ≤ level lam₂ (levelIndex lam₂ i i)
    rw [level_levelIndex, level_levelIndex, (h i j j).1]
    exact ((h i j j).2.2.2.1).trans (min_le_left _ _)
  have hrb : r ≤ b := by
    apply (level_le_iff lam₂).mp
    show level lam₂ (levelIndex lam₂ i j) ≤ level lam₂ (levelIndex lam₂ j j)
    rw [level_levelIndex, level_levelIndex, (h j i i).1]
    exact ((h i j j).2.2.2.1).trans (min_le_right _ _)
  constructor
  · rintro (hr | ⟨l, hl, heq⟩)
    · exact ⟨Or.inl hr, Or.inl hr⟩
    · have hv := (levelVertex_eq_iff h l i j).mpr (Or.inr ((hcut l).mp hl))
      exact ⟨Or.inr ⟨l, hl.trans hra, heq⟩, Or.inr ⟨l, hl.trans hrb, heq.trans hv⟩⟩
  · rintro ⟨hxi | ⟨l, hla, hxi⟩, hxj | ⟨l', _, hxj⟩⟩
    · exact Or.inl hxi
    · exact Or.inl hxi
    · exact Or.inl hxj
    · have hv := hxi.symm.trans hxj
      have hrank := congrArg (layerRank h) hv
      rw [levelVertex_rank, levelVertex_rank] at hrank
      have hll : l = l' := Fin.ext (Nat.add_right_cancel hrank)
      subst l'
      refine Or.inr ⟨l, ?_, hxi⟩
      rcases (levelVertex_eq_iff h l i j).mp hv with hij | hij
      · subst j
        exact hla
      · exact (hcut l).mpr hij

theorem exists_rootedMetricTree_of_isTreeData {m : ℕ} {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree m, T.height = lam ∧ T.branchHeight = lam₂ := by
  let T := layerTree h
  refine ⟨T, funext fun i => ?_, funext fun i => funext fun j => ?_⟩
  · have hweight := pathWeight_levelVertex h (levelIndex lam₂ i i) i
    rw [level_levelIndex, (h i i i).1] at hweight
    rw [← hweight]
    unfold RootedMetricTree.height pathWeight
    apply Finset.sum_congr
    · ext e
      simp only [List.mem_toFinset]
      rfl
    · intro e _
      rfl
  · let c := levelVertex h (levelIndex lam₂ i j) i
    obtain ⟨a, hs, he⟩ := T.exists_commonAncestor (T.mark i) (T.mark j)
    have hc : ∀ x, x ∈ (T.path c).support ↔ x ∈ (T.path a).support :=
      fun x => (layerPath_commonSupport h i j x).trans (hs x).symm
    have hac := (hc a).mpr (T.path a).end_mem_support
    have hca := (hc c).mp (T.path c).end_mem_support
    have heq : a = c := by
      by_contra hne
      let _ : DecidableEq T.V := fun x y => Classical.propDecidable (x = y)
      have hlt : (T.path a).length < (T.path c).length := by
        rw [T.path_eq_takeUntil hac]
        exact (T.path c).length_takeUntil_lt_length hac hne
      have hle : (T.path c).length ≤ (T.path a).length := by
        rw [T.path_eq_takeUntil hca]
        exact (T.path a).length_takeUntil_le_length hca
      exact hlt.not_ge hle
    subst a
    have hweight := pathWeight_levelVertex h (levelIndex lam₂ i j) i
    rw [level_levelIndex] at hweight
    rw [← hweight]
    unfold RootedMetricTree.branchHeight pathWeight
    apply Finset.sum_congr
    · ext e
      simpa only [List.mem_toFinset, Finset.mem_inter, RootedMetricTree.Prec] using (he e).symm
    · intro e _
      rfl

end

end MatrixChaos.Provider
