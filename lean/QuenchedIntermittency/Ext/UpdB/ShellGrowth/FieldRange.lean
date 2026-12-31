module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.ShellBounds
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoiseLaw

/-! # The range of dependence of the shells

The shell on a set `U` is a function of the shot field at distance at most `1/10` from `U`, hence of
the points at distance less than `1/5` from `U`. For two sets at distance at least `√d > 2/5`
these are disjoint sets of points, so the two restrictions of the shell are independent. The
argument allows the removal of the points in any set of cells, as the cut-off only makes the
supports of the kernels smaller. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions AnomalousScaling.TwoLevel QuenchedIntermittency.OrderTilt
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

open scoped Classical in
/-- The entry of the contribution of a marked point, cut off on the cells of `S`. -/
private noncomputable def cutEntry (S : Set (Fin 2 × (Fin d → ℤ)))
    (i : Vec d × Fin 2 × Fin d × Fin d) (p : Fin 2 × (Fin d → ℝ) × Mat d) : ℝ :=
  if cellOf p ∈ S then 0 else shotEntry i p

private theorem measurable_cutEntry (S : Set (Fin 2 × (Fin d → ℤ)))
    (i : Vec d × Fin 2 × Fin d × Fin d) : Measurable (cutEntry S i) :=
  Measurable.ite (measurableSet_cellOf S) measurable_const (measurable_shotEntry i)

private theorem cellFinite_cutEntry (S : Set (Fin 2 × (Fin d → ℤ)))
    (i : Vec d × Fin 2 × Fin d × Fin d) : CellFinite cellPoint (cutEntry S i) := by
  obtain ⟨t, ht⟩ := (cellFinite_shotEntry i).exists_finset
  exact .of_finset fun c hc y ↦ by rw [cutEntry, ht c hc y, ite_self]

private theorem cutEntry_eq_zero (S : Set (Fin 2 × (Fin d → ℤ)))
    {i : Vec d × Fin 2 × Fin d × Fin d} {p : Fin 2 × (Fin d → ℝ) × Mat d}
    (h : 1 / 10 ≤ vecNorm (i.1 - p.2.1)) : cutEntry S i p = 0 := by
  rw [cutEntry, shotEntry_eq_zero h, ite_self]

/-- The indices of the entries of the noise which the shell on `U` reads. -/
private abbrev Near (U : Set (Vec d)) : Type :=
  {i : Vec d × Fin 2 × Fin d × Fin d // ∃ x ∈ U, vecNorm (x - i.1) ≤ 1 / 10}

private noncomputable def nearNoise (S : Set (Fin 2 × (Fin d → ℤ))) (U : Set (Vec d))
    (η : ShotConfig d) (i : Near U) : ℝ := pointSum cellPoint (cutEntry S i.1) η

private theorem comap_shellValues_le (A amp : ℝ) (S : Set (Fin 2 × (Fin d → ℤ))) (U : Set (Vec d)) :
    (shellValues U).comap (fun η ↦ bumpShell A amp (removeCells S η)) ≤
      MeasurableSpace.comap (nearNoise S U) inferInstance := by
  let m : MeasurableSpace (ShotConfig d) := MeasurableSpace.comap (nearNoise S U) inferInstance
  have hm : Measurable[m] (nearNoise S U) := comap_measurable _
  simp only [shellValues, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun x hx ↦ ?_
  refine measurable_iff_comap_le.1 (@measurable_clipShell_apply d A amp _ m
    (fun η ↦ shotField (removeCells S η)) x fun y hy ↦ ?_)
  refine @measurable_pi_iff _ _ _ m _ _ |>.2 fun s ↦
    @Measurable.of_eval_matrix _ _ _ _ _ m _ fun a b ↦ ?_
  have h : (fun η : ShotConfig d ↦ (shotField (removeCells S η)).1 y s a b) =
      fun η ↦ nearNoise S U η ⟨(y, s, a, b), x, hx, hy⟩ := by
    funext η
    rw [shotField_apply, pointSum_removeCells]
    rfl
  rw [h]
  exact (measurable_pi_apply _).comp hm

/-- The range of the shells made of the noise without the points in the cells of `S`. -/
theorem indep_shellValues_removeCells [NeZero d] (A amp : ℝ) (lam₂ : ℝ≥0)
    (S : Set (Fin 2 × (Fin d → ℤ))) {U V : Set (Vec d)}
    (hUV : ∀ x ∈ U, ∀ y ∈ V, √d ≤ vecNorm (x - y)) :
    Indep (shellValues U) (shellValues V)
      ((shotNoise d lam₂).map fun η ↦ bumpShell A amp (removeCells S η)) := by
  have hΦ : Measurable fun η : ShotConfig d ↦ bumpShell A amp (removeCells S η) :=
    (measurable_bumpShell A amp).comp (measurable_removeCells S)
  have hd : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hind : IndepFun (nearNoise S U) (nearNoise S V) (shotNoise d lam₂) := by
    refine indepFun_pointSum measurable_cellPoint _ _ (fun i ↦ measurable_cutEntry S i.1)
      (fun i ↦ measurable_cutEntry S i.1) (fun i ↦ cellFinite_cutEntry S i.1)
      (fun i ↦ cellFinite_cutEntry S i.1) ?_
    rintro ⟨i, x, hx, hxi⟩ ⟨k, y, hy, hyk⟩ p
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1' := not_le.1 fun h ↦ h1 (cutEntry_eq_zero S h)
    have h2' := not_le.1 fun h ↦ h2 (cutEntry_eq_zero S h)
    have h3 := chain_vecNorm_add_le (x - i.1 + (i.1 - p.2.1)) (p.2.1 - k.1 + (k.1 - y))
    have h4 := chain_vecNorm_add_le (x - i.1) (i.1 - p.2.1)
    have h5 := chain_vecNorm_add_le (p.2.1 - k.1) (k.1 - y)
    rw [vecNorm_sub_rev p.2.1 k.1, vecNorm_sub_rev k.1 y] at h5
    rw [show x - i.1 + (i.1 - p.2.1) + (p.2.1 - k.1 + (k.1 - y)) = x - y by abel] at h3
    linarith only [h1', h2', h3, h4, h5, hxi, hyk, hd, hUV x hx y hy]
  rw [Indep_iff]
  intro s t hs ht
  have hs' := shellValues_le U s hs
  have ht' := shellValues_le V t ht
  rw [Measure.map_apply hΦ (hs'.inter ht'), Measure.map_apply hΦ hs', Measure.map_apply hΦ ht',
    Set.preimage_inter]
  exact (Indep_iff _ _ _).1 hind _ _ (comap_shellValues_le A amp S U _ ⟨s, hs, rfl⟩)
    (comap_shellValues_le A amp S V _ ⟨t, ht, rfl⟩)

/-- The shell has range `√d`: its restrictions to two sets at distance at least `√d` are
independent. -/
theorem indep_shellValues_shellLaw [NeZero d] (A amp : ℝ) (lam₂ : ℝ≥0) {U V : Set (Vec d)}
    (hUV : ∀ x ∈ U, ∀ y ∈ V, √d ≤ vecNorm (x - y)) :
    Indep (⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance)
      (⨆ x ∈ V, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance)
      (bumpLaw d A amp lam₂).toMeasure := by
  have h := indep_shellValues_removeCells A amp lam₂ ∅ hUV
  simp only [removeCells_empty] at h
  exact h

end QuenchedIntermittency.ShellGrowth
