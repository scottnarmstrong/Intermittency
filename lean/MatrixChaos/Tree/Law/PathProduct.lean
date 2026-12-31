module

public import MatrixChaos.Tree.Law.Driver
public import MatrixChaos.Common.Euler.Defs.Product
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Tree.Law.PathEuler
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.leftBrownian_spec
import Mathlib.Topology.Instances.Matrix

/-! # The Euler limit of a path equals its ordered edge product

Concatenating the dyadic partitions of the edges gives an Euler product that factors exactly.
The mesh estimate identifies its limit with the limit along dyadic partitions of the whole path.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace MatrixChaos.Tree

/-- The dyadic grid, with its single distinct point on the zero interval. -/
@[expose] noncomputable def pathDyadic (s : ℝ≥0) (n : ℕ) : List ℝ≥0 :=
  if s = 0 then [0] else uniformPartition s (2 ^ n)

private theorem isPartition_pathDyadic (s : ℝ≥0) (n : ℕ) : IsPartition s (pathDyadic s n) := by
  by_cases h : s = 0
  · subst s
    simp only [pathDyadic, ite_true]
    exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩
  · simpa only [pathDyadic, ite_eq_right h] using
      isPartition_uniformPartition (pos_of_ne_zero h) (N := 2 ^ n) (by positivity)

private theorem mesh_pathDyadic (s : ℝ≥0) (n : ℕ) : mesh (pathDyadic s n) = s / (2 ^ n : ℕ) := by
  by_cases h : s = 0
  · simp [pathDyadic, h]
  · rw [pathDyadic, ite_eq_right h, mesh_uniformPartition s (by positivity)]

private noncomputable def aligned {E : Type*} (len : E → ℝ≥0) (n : ℕ) : List E → List ℝ≥0
  | [] => [0]
  | e :: es => pathDyadic (len e) n ++ (aligned len n es).tail.map (len e + ·)

private theorem isPartition_aligned {E : Type*} (len : E → ℝ≥0) (n : ℕ) (es : List E) :
    IsPartition (pathLength len es) (aligned len n es) := by
  induction es with
  | nil => exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩
  | cons e es ih => exact (isPartition_pathDyadic (len e) n).append ih

private theorem mesh_aligned {E : Type*} (len : E → ℝ≥0) (n : ℕ) (es : List E) :
    mesh (aligned len n es) ≤ pathLength len es / (2 ^ n : ℕ) := by
  induction es with
  | nil => simp [aligned]
  | cons e es ih =>
    rw [aligned, (isPartition_pathDyadic (len e) n).mesh_append (isPartition_aligned len n es),
      mesh_pathDyadic, max_le_iff, pathLength_cons]
    exact ⟨div_le_div_of_nonneg_right le_self_add zero_le,
      ih.trans (div_le_div_of_nonneg_right le_add_self zero_le)⟩

variable {E Ω : Type*} {d : ℕ} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {len : E → ℝ≥0} {β : ℝ}

private theorem pathDriver_before (es : List E) {a t : ℝ≥0} (ht : t ≤ a) (ω : E → Ω) :
    pathDriver G len β a es t ω = pathDriver G len β a es 0 ω := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [pathDriver_cons, pathDriver_cons, ih (ht.trans le_self_add)]
    simp [edgeClock, tsub_eq_zero_of_le ht]

private theorem pathDriver_shift (es : List E) (a b t : ℝ≥0) (ω : E → Ω) :
    pathDriver G len β (a + b) es (a + t) ω = pathDriver G len β b es t ω := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [pathDriver_cons, edgeClock, add_tsub_add_eq_tsub_left, add_assoc, ih]

private theorem eulerProd_aligned (es : List E) (n : ℕ) (ω : E → Ω) :
    eulerProd (pathDriver G len β 0 es) (aligned len n es) ω =
      (es.reverse.map fun e => eulerProduct G β (len e) (2 ^ n) (ω e)).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    let B := pathDriver G len β 0 (e :: es)
    change eulerProd B (pathDyadic (len e) n ++ (aligned len n es).tail.map (len e + ·)) ω = _
    rw [eulerProd_append B (isPartition_pathDyadic (len e) n).2.1 (isPartition_aligned len n es).1]
    have h₁ : eulerProd B (pathDyadic (len e) n) ω = eulerProduct G β (len e) (2 ^ n) (ω e) := by
      by_cases h : len e = 0
      · simp [pathDyadic, h, eulerProduct_eq_eulerProd]
      · rw [eulerProduct_eq_eulerProd, pathDyadic, ite_eq_right h]
        apply eulerProd_congr
        intro p hp
        obtain ⟨hp₁, hp₂⟩ := List.of_mem_zip hp
        have hπ := isPartition_pathDyadic (len e) n
        rw [pathDyadic, ite_eq_right h] at hπ
        have h₁ := hπ.le_of_mem hp₁
        have h₂ := hπ.le_of_mem (List.mem_of_mem_tail hp₂)
        dsimp only [B]
        simp only [pathDriver_cons, zero_add, edgeClock, tsub_zero, min_eq_right h₁,
          min_eq_right h₂, pathDriver_before es h₁ ω, pathDriver_before es h₂ ω,
          add_sub_add_right_eq_sub]
    have h₂ : eulerProd (fun t ω => B (len e + t) ω - B (len e) ω) (aligned len n es) ω =
        eulerProd (pathDriver G len β 0 es) (aligned len n es) ω := by
      apply eulerProd_congr
      intro p _
      have hB (t : ℝ≥0) : B (len e + t) ω =
          β • G (len e) (ω e) + pathDriver G len β 0 es t ω := by
        dsimp only [B]
        rw [pathDriver_cons]
        simp only [edgeClock, tsub_zero, min_eq_left le_self_add, zero_add]
        simpa only [add_zero] using
          congrArg (β • G (len e) (ω e) + ·) (pathDriver_shift (G := G) (len := len) (β := β) es (len e) 0 t ω)
      simp only [sub_sub_sub_cancel_right, hB, add_sub_add_left_eq_sub]
    simp only [h₁, h₂, ih, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]

variable [Fintype E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 : ℝ}

/-- The whole-path Euler products converge to the product of the edge Brownian values. -/
theorem tendstoInL2_pathProduct (hG : IsSlBrownian P G σS2 σΩ2) {es : List E} (he : es.Nodup) :
    TendstoInL2 (Measure.pi fun _ : E => P)
      (fun n => eulerProd (pathDriver G len β 0 es) (pathDyadic (pathLength len es) n)) atTop
      (fun ω => (es.reverse.map fun e => leftBrownian hG β (len e) (ω e)).prod) := by
  let B := pathDriver G len β 0 es
  let Q := Measure.pi fun _ : E => P
  obtain ⟨L, _, hL⟩ := (pathDriver_isEulerDriver (len := len) (β := β) hG he).exists_limit
  have hn : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hc : Tendsto (fun n => ((pathLength len es : ℝ≥0) : ℝ) / ((2 : ℕ) ^ n : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have ha := hL atTop (fun n => aligned len n es)
    (Eventually.of_forall fun n => isPartition_aligned len n es) <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (Eventually.of_forall fun n => (mesh (aligned len n es)).coe_nonneg)
      (Eventually.of_forall fun n => by
        exact_mod_cast mesh_aligned len n es)
  have hd := hL atTop (fun n => pathDyadic (pathLength len es) n)
    (Eventually.of_forall fun n => isPartition_pathDyadic _ n) (by
      simp only [mesh_pathDyadic, NNReal.coe_div, NNReal.coe_natCast]
      exact hc)
  let A (n : ℕ) (ω : Ω) (e : E) := Matrix.of.symm (eulerProduct G β (len e) (2 ^ n) ω)
  let F (ω : Ω) (e : E) := Matrix.of.symm (leftBrownian hG β (len e) ω)
  have ht : TendstoInMeasure P A atTop F :=
    tendstoInMeasure_pi fun e => (leftBrownian_spec hG β (len e)).1.tendstoInMeasure
  obtain ⟨ns, hns, hF⟩ := ht.exists_seq_tendsto_ae
  have hEdge (e : E) : ∀ᵐ ω ∂Q,
      Tendsto (fun n => A (ns n) (ω e) e) atTop (𝓝 (F (ω e) e)) :=
    (measurePreserving_eval (fun _ : E => P) e).quasiMeasurePreserving.ae
      (hF.mono fun ω hω => tendsto_pi_nhds.mp hω e)
  obtain ⟨ms, hms, hL⟩ := (ha.tendstoInMeasure.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have heq : ∀ᵐ ω ∂Q, L ω = (es.reverse.map fun e => leftBrownian hG β (len e) (ω e)).prod := by
    filter_upwards [hL, ae_all_iff.2 hEdge] with ω hl hEdges
    have hprod (xs : List E) : Tendsto
        (fun n => (xs.map fun e => eulerProduct G β (len e) (2 ^ ns (ms n)) (ω e)).prod)
        atTop (𝓝 ((xs.map fun e => leftBrownian hG β (len e) (ω e)).prod)) := by
      induction xs with
      | nil => exact tendsto_const_nhds
      | cons e xs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hEdge' : Tendsto (fun n => eulerProduct G β (len e) (2 ^ ns (ms n)) (ω e))
            atTop (𝓝 (leftBrownian hG β (len e) (ω e))) :=
          (hEdges e).comp hms.tendsto_atTop
        exact hEdge'.mul ih
    change Tendsto (fun n => eulerProd B (aligned len (ns (ms n)) es) ω) atTop (𝓝 (L ω)) at hl
    simp only [B, eulerProd_aligned] at hl
    exact tendsto_nhds_unique (X := Fin d → Fin d → ℝ) hl (hprod es.reverse)
  refine ⟨fun i j => (hd.1 i j).ae_eq (heq.mono fun _ h => congrArg (fun M => M i j) h),
    fun i j => ?_⟩
  refine (hd.2 i j).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [heq] with ω hω
  rw [hω]

end MatrixChaos.Tree
