module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Flat.Every.Osc
import ScalarMultifractal.Levels.Surfaces.Geometry

/-!
# The implication for one parent as a condition on a finite array of matrices

Source: `sections/07-levels.tex:135` (proof of Proposition 7.5, Step 7). The implication "if the cell `I` is
eligible, it has many children" depends on the masses of finitely many cubes. These are quadratic forms of
finitely many matrices. For the array of these matrices, the relaxed implication is a closed condition, and
the failure of the implication for some direction is a Borel condition, as the sphere is compact.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

open Parent

variable {d : ℕ}

/-- The trace of `B`, or its quadratic form at a unit vector. -/
@[expose] noncomputable def quadMass (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (B : Mat d) : ℝ≥0∞ :=
  match e with
  | none => ENNReal.ofReal (Matrix.trace B)
  | some ξ => ENNReal.ofReal (vecDot ξ.1 (matVecMul B ξ.1))

theorem energyCellMass_eq_quadMass (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (A : VectorMeasure (Vec d) (Mat d)) (E : Set (Vec d)) : energyCellMass e A E = quadMass e (A E) := by
  cases e <;> rfl

theorem quadMass_ne_top (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (B : Mat d) : quadMass e B ≠ ⊤ := by
  cases e <;> exact ENNReal.ofReal_ne_top

private theorem continuous_quadForm :
    Continuous fun x : Mat d × Vec d ↦ ENNReal.ofReal (vecDot x.2 (matVecMul x.1 x.2)) := by
  refine ENNReal.continuous_ofReal.comp ?_
  simp only [vecDot, matVecMul]
  fun_prop

private theorem continuous_quadMass (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
    Continuous (quadMass e) := by
  cases e with
  | none => exact ENNReal.continuous_ofReal.comp (continuous_id.matrix_trace)
  | some ξ => exact continuous_quadForm.comp (by fun_prop : Continuous fun B : Mat d ↦ (B, ξ.1))

/-- The closed cube `81 Q` for the child `Q` of index `z`. -/
@[expose] def bigChild (m : ℕ) (z : Fin d → ℤ) : Set (Vec d) := closure (cube (latticePt (childScale m) z) (childScale m + 4))

/-- The indices of the cells `Q` of scale `-m - L` with `Q` and the closure of `81 Q` in `27 I`. -/
@[expose] def childCells (c : Vec d) (m : ℕ) : Set (Fin d → ℤ) :=
  {z | cube (latticePt (childScale m) z) (childScale m) ⊆ cube c (3 - (m : ℤ)) ∧ bigChild m z ⊆ cube c (3 - (m : ℤ))}

/-- The families of cells of scale `-m - L` in `27 I` which are admitted as children, before any
condition on the masses. -/
@[expose] def families (c : Vec d) (m : ℕ) (r : ℝ) : Set (Finset (Fin d → ℤ)) :=
  {𝒬 | (3 : ℝ) ^ (r * parentDepth m) ≤ 𝒬.card ∧
    (𝒬 : Set (Fin d → ℤ)).PairwiseDisjoint (bigChild m) ∧ ∀ z ∈ 𝒬, z ∈ childCells c m}

/-- The indices of the cells of scale `-m - L` in `27 I` form a finite set. -/
theorem exists_finset_cells (c : Vec d) (m : ℕ) : ∃ 𝒵 : Finset (Fin d → ℤ), ∀ z : Fin d → ℤ,
    cube (latticePt (childScale m) z) (childScale m) ⊆ cube c (3 - (m : ℤ)) → z ∈ 𝒵 := by
  have h : 3 * (3 : ℝ) ^ childScale m ≤ 3 ^ (3 - (m : ℤ)) := by
    rw [← zpow_one_add₀ three_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by unfold childScale; omega)
  obtain ⟨F, hF, -⟩ := Surfaces.exists_finset_latticePt c (childScale m) h
  refine ⟨F, fun z hz ↦ hF z ?_⟩
  have h1 : latticePt (childScale m) z ∈ cube c (3 - (m : ℤ)) := hz (by
    rw [Dimension.cube_eq_ball]
    exact Metric.mem_ball_self (by positivity))
  rw [Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm] at h1
  have : (0 : ℝ) < 3 ^ (3 - (m : ℤ)) := by positivity
  linarith

theorem finite_families (c : Vec d) (m : ℕ) (r : ℝ) : (families c m r).Finite := by
  obtain ⟨𝒵, h𝒵⟩ := exists_finset_cells c m
  exact (𝒵.powerset.finite_toSet).subset fun 𝒬 h𝒬 ↦
    Finset.mem_coe.2 (Finset.mem_powerset.2 fun z hz ↦ h𝒵 z (h𝒬.2.2 z hz).1)

/-- The conditions on the masses `q x k` of the cubes `x + □_k` for the family `𝒬` of children. -/
@[expose] def MassBounds (c : Vec d) (m : ℕ) (t δ κ : ℝ) (𝒬 : Finset (Fin d → ℤ)) (q : Vec d → ℤ → ℝ≥0∞) : Prop :=
  ∀ z ∈ 𝒬,
    ENNReal.ofReal ((3 : ℝ) ^ (-((t + δ) * parentDepth m))) * q c (-(m : ℤ)) ≤
      q (latticePt (childScale m) z) (childScale m) ∧
    q (latticePt (childScale m) z) (childScale m) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((t - δ) * parentDepth m))) * q c (-(m : ℤ)) ∧
    q (latticePt (childScale m) z) (childScale m + 4) ≤
      ENNReal.ofReal κ * q (latticePt (childScale m) z) (childScale m)

/-- For a cell of positive finite mass, `HasChildren` is a finite union of systems of inequalities. -/
theorem hasChildren_iff {μ : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ} {r t δ κ : ℝ}
    (h0 : μ (cube c (-(m : ℤ))) ≠ 0) (htop : μ (cube c (-(m : ℤ))) ≠ ⊤) :
    HasChildren μ c m r t δ κ ↔
      ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 fun x k ↦ μ (cube x k) := by
  constructor
  · rintro ⟨𝒬, h1, h2, h3⟩
    refine ⟨𝒬, ⟨h1, h2, fun z hz ↦ ⟨(h3 z hz).1, (h3 z hz).2.1⟩⟩, fun z hz ↦ ?_⟩
    obtain ⟨-, -, a1, a2, a3⟩ := h3 z hz
    exact ⟨(ENNReal.le_div_iff_mul_le (.inl h0) (.inl htop)).1 a1, (ENNReal.div_le_iff h0 htop).1 a2, a3⟩
  · rintro ⟨𝒬, ⟨h1, h2, h3⟩, h4⟩
    refine ⟨𝒬, h1, h2, fun z hz ↦ ?_⟩
    obtain ⟨a1, a2, a3⟩ := h4 z hz
    exact ⟨(h3 z hz).1, (h3 z hz).2, (ENNReal.le_div_iff_mul_le (.inl h0) (.inl htop)).2 a1,
      (ENNReal.div_le_iff h0 htop).2 a2, a3⟩

section Closed

variable {X : Type*} [TopologicalSpace X]

/-- The conditions on the masses are closed if the masses depend continuously on a parameter. -/
private theorem isClosed_massBounds {q : X → Vec d → ℤ → ℝ≥0∞} (hq : ∀ x k, Continuous fun a ↦ q a x k)
    (c : Vec d) (m : ℕ) (r t δ κ : ℝ) :
    IsClosed {a | ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 (q a)} := by
  have h : {a | ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 (q a)} =
      ⋃ 𝒬 ∈ families c m r, {a | MassBounds c m t δ κ 𝒬 (q a)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  have hc (s : ℝ) (x : Vec d) (k : ℤ) : Continuous fun a ↦ ENNReal.ofReal s * q a x k :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hq x k)
  rw [h]
  refine (finite_families c m r).isClosed_biUnion fun 𝒬 _ ↦ ?_
  simp only [MassBounds, Set.ofPred_forall]
  exact isClosed_biInter fun z _ ↦ (isClosed_le (hc _ _ _) (hq _ _)).inter
    ((isClosed_le (hq _ _) (hc _ _ _)).inter (isClosed_le (hq _ _) (hc _ _ _)))

/-- **The relaxed implication is closed.** The eligibility is written with strict inequalities. -/
theorem isClosed_relaxed {A : X → Vec d → ℤ → Mat d} (hA : ∀ x k, Continuous fun a ↦ A a x k) (c : Vec d) (m : ℕ)
    (u v r t δ κ : ℝ) :
    IsClosed {a | ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      ENNReal.ofReal u < quadMass e (A a c (-(m : ℤ))) →
      quadMass e (A a c (4 - (m : ℤ))) < ENNReal.ofReal v * quadMass e (A a c (-(m : ℤ))) →
      ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 fun x k ↦ quadMass e (A a x k)} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun e ↦ ?_
  have hq (x k) : Continuous fun a ↦ quadMass e (A a x k) := (continuous_quadMass e).comp (hA x k)
  have h : {a | ENNReal.ofReal u < quadMass e (A a c (-(m : ℤ))) →
      quadMass e (A a c (4 - (m : ℤ))) < ENNReal.ofReal v * quadMass e (A a c (-(m : ℤ))) →
      ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 fun x k ↦ quadMass e (A a x k)} =
      {a | quadMass e (A a c (-(m : ℤ))) ≤ ENNReal.ofReal u} ∪
        ({a | ENNReal.ofReal v * quadMass e (A a c (-(m : ℤ))) ≤ quadMass e (A a c (4 - (m : ℤ)))} ∪
          {a | ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 fun x k ↦ quadMass e (A a x k)}) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rw [← not_lt, ← not_lt]
    tauto
  have hv : Continuous fun a ↦ ENNReal.ofReal v * quadMass e (A a c (-(m : ℤ))) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hq _ _)
  have h' := (isClosed_le (hq c (-(m : ℤ))) (continuous_const (y := ENNReal.ofReal u))).union
    ((isClosed_le hv (hq c (4 - (m : ℤ)))).union (isClosed_massBounds hq c m r t δ κ))
  rw [← h] at h'
  simpa only [Set.ofPred_forall] using h'

end Closed

/-- The projection of the intersection of a closed and an open set along a compact space is Borel. -/
private theorem measurableSet_exists {X K : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoEMetricSpace K] [CompactSpace K] [TopologicalSpace.PseudoMetrizableSpace X] {C U : Set (X × K)}
    (hC : IsClosed C) (hU : IsOpen U) : MeasurableSet {x | ∃ k, (x, k) ∈ C ∧ (x, k) ∈ U} := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have h : {x | ∃ k, (x, k) ∈ C ∧ (x, k) ∈ U} = ⋃ n, Prod.fst '' (C ∩ F n) := by
    ext x
    simp only [← hFU, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right, Set.mem_inter_iff]
    constructor
    · rintro ⟨k, h1, n, h2⟩
      exact ⟨n, k, h1, h2⟩
    · rintro ⟨n, k, h1, h2⟩
      exact ⟨k, h1, n, h2⟩
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMap_fst_of_compactSpace _ (hC.inter (hF n))).measurableSet

/-- **The failure of the implication is Borel.** -/
theorem measurableSet_failure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {A : X → Vec d → ℤ → Mat d} (hA : ∀ x k, Continuous fun a ↦ A a x k)
    (c : Vec d) (m : ℕ) (u v r t δ κ : ℝ) :
    MeasurableSet {a | ∃ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      (ENNReal.ofReal u ≤ quadMass e (A a c (-(m : ℤ))) ∧
        quadMass e (A a c (4 - (m : ℤ))) ≤ ENNReal.ofReal v * quadMass e (A a c (-(m : ℤ)))) ∧
      ¬ ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 fun x k ↦ quadMass e (A a x k)} := by
  have : CompactSpace {ξ : Vec d // Book.Ch02.vecNorm ξ = 1} :=
    isCompact_iff_compactSpace.1 QuenchedIntermittency.Flat.qievery_isCompact_sphere
  have key {Y : Type _} [TopologicalSpace Y] {q : Y → Vec d → ℤ → ℝ≥0∞} (hq : ∀ x k, Continuous fun a ↦ q a x k) :
      IsClosed {a | ENNReal.ofReal u ≤ q a c (-(m : ℤ)) ∧
        q a c (4 - (m : ℤ)) ≤ ENNReal.ofReal v * q a c (-(m : ℤ))} ∧
      IsOpen {a | ¬ ∃ 𝒬 ∈ families c m r, MassBounds c m t δ κ 𝒬 (q a)} :=
    ⟨(isClosed_le continuous_const (hq _ _)).inter (isClosed_le (hq _ _)
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hq _ _))),
      (isClosed_massBounds hq c m r t δ κ).isOpen_compl⟩
  have h1 := key (q := fun a x k ↦ quadMass none (A a x k)) fun x k ↦ (continuous_quadMass none).comp (hA x k)
  have h2 := key (Y := X × {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (q := fun a x k ↦ quadMass (some a.2) (A a.1 x k)) fun x k ↦
      continuous_quadForm.comp (((hA x k).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  convert (h1.1.measurableSet.inter h1.2.measurableSet).union (measurableSet_exists h2.1 h2.2) using 1
  ext a
  simp only [Option.exists, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]

end ScalarMultifractal.Levels.OneParent
