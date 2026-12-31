module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldMarks
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShell
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoiseCells
import Mathlib.MeasureTheory.Function.Floor

/-! # The shot noise and the shells made of it

The noise has two species of points in `ℝ^d` with marks of law `markLaw d`: the light ones, of
intensity one, and the heavy ones, of intensity `lam₂`. `shotField η` sums over the points `(x, E)`
of each species the matrices `β(· - x) E`; it is continuous for every configuration `η`, and
`bumpShell A amp η = clipShell A amp (shotField η)`.

`removeCells S η` removes the points in the cells of `S`, and `removeBox` those in `[-2,2)^d`. The
shot field after a removal is the sum of the same kernels cut off on the cells of `S`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

section Remove

variable {κ Y σ E : Type*}

open scoped Classical in
/-- The configuration without its points in the cells of `S`. -/
@[expose] noncomputable def removeCells (S : Set κ) (η : Config κ Y) : Config κ Y :=
  fun c ↦ if c ∈ S then (0, (η c).2) else η c

@[simp] theorem removeCells_empty (η : Config κ Y) : removeCells ∅ η = η := by
  funext c
  simp [removeCells]

theorem removeCells_of_notMem {S : Set κ} {c : κ} (hc : c ∉ S) (η : Config κ Y) :
    removeCells S η c = η c := ite_eq_right hc

/-- The removal reads only the cells off `S` and the unused sequences. -/
theorem removeCells_fst_of_mem {S : Set κ} {c : κ} (hc : c ∈ S) (η : Config κ Y) :
    (removeCells S η c).1 = 0 := by
  simp [removeCells, hc]

theorem measurable_removeCells [MeasurableSpace Y] (S : Set κ) :
    Measurable (removeCells S : Config κ Y → Config κ Y) := by
  refine measurable_pi_iff.2 fun c ↦ ?_
  by_cases hc : c ∈ S
  · simp only [removeCells, hc, ite_true]
    exact measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply c))
  · simp only [removeCells, hc, ite_false]
    exact measurable_pi_apply c

/-- The cell of a marked point. -/
@[expose] noncomputable def cellOf (p : σ × (Fin d → ℝ) × E) : σ × (Fin d → ℤ) :=
  (p.1, fun i ↦ ⌊p.2.1 i⌋)

@[simp] theorem cellOf_cellPoint (c : σ × (Fin d → ℤ)) (y : (Fin d → ℝ) × E) :
    cellOf (cellPoint c y) = c :=
  Prod.ext rfl (funext fun i ↦ floor_cellPoint c y i)

open scoped Classical in
/-- Sums over the points after a removal are sums of the cut-off function. -/
theorem pointSum_removeCells {V : Type*} [AddCommMonoid V] (S : Set (σ × (Fin d → ℤ)))
    (f : σ × (Fin d → ℝ) × E → V) (η : Config (σ × (Fin d → ℤ)) ((Fin d → ℝ) × E)) :
    pointSum cellPoint f (removeCells S η) =
      pointSum cellPoint (fun p ↦ if cellOf p ∈ S then 0 else f p) η := by
  refine finsum_congr fun c ↦ ?_
  by_cases hc : c ∈ S
  · simp [removeCells, hc]
  · simp [removeCells, hc]

theorem measurableSet_cellOf [Countable σ] [MeasurableSpace σ] [MeasurableSingletonClass σ]
    [MeasurableSpace E] (S : Set (σ × (Fin d → ℤ))) :
    MeasurableSet {p : σ × (Fin d → ℝ) × E | cellOf p ∈ S} := by
  have h : Measurable (cellOf : σ × (Fin d → ℝ) × E → σ × (Fin d → ℤ)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i ↦ Int.measurable_floor.comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  exact h S.to_countable.measurableSet

end Remove

/-- The configurations of the marked points of two species, sorted into unit cells. -/
abbrev ShotConfig (d : ℕ) : Type := Config (Fin 2 × (Fin d → ℤ)) ((Fin d → ℝ) × Mat d)

/-- The law of the noise: light points (species `0`) of intensity one and heavy points (species `1`)
of intensity `lam₂`, with independent marks of law `markLaw d`. -/
@[expose] noncomputable def shotNoise (d : ℕ) (lam₂ : ℝ≥0) : Measure (ShotConfig d) :=
  noise (fun c ↦ ![1, lam₂] c.1) ((cubeUniform d).prod (markLaw d))

instance (d : ℕ) (lam₂ : ℝ≥0) : IsProbabilityMeasure (shotNoise d lam₂) := by
  unfold shotNoise
  infer_instance

/-- The entry `(a, b)` of the contribution of a marked point to the species `s` at `y`, for the
index `(y, s, a, b)`. -/
@[expose] noncomputable def shotEntry (i : Vec d × Fin 2 × Fin d × Fin d)
    (p : Fin 2 × (Fin d → ℝ) × Mat d) : ℝ :=
  if p.1 = i.2.1 then spreadKernel (i.1 - p.2.1) * p.2.2 i.2.2.1 i.2.2.2 else 0

theorem shotEntry_eq_zero {i : Vec d × Fin 2 × Fin d × Fin d} {p : Fin 2 × (Fin d → ℝ) × Mat d}
    (h : 1 / 10 ≤ vecNorm (i.1 - p.2.1)) : shotEntry i p = 0 := by
  rw [shotEntry, spreadKernel_eq_zero h, zero_mul, ite_self]

theorem measurable_shotEntry (i : Vec d × Fin 2 × Fin d × Fin d) : Measurable (shotEntry i) := by
  refine Measurable.ite (measurable_fst (measurableSet_singleton i.2.1)) ?_ measurable_const
  refine Measurable.mul (continuous_spreadKernel.measurable.comp
    (measurable_const.sub (measurable_fst.comp measurable_snd))) ?_
  exact (measurable_snd.comp measurable_snd).eval_matrix

private theorem shotEntry_eq_zero_of_norm {i : Vec d × Fin 2 × Fin d × Fin d} {R : ℝ}
    (hi : ‖i.1‖ ≤ R) {s : Fin 2} {x : Fin d → ℝ} {e : Mat d} (hx : R + 1 ≤ ‖x‖) :
    shotEntry i (s, x, e) = 0 := by
  refine shotEntry_eq_zero ?_
  have h1 := norm_sub_norm_le x i.1
  have h2 := ShellField.norm_vec_le_vecNorm (i.1 - x)
  rw [norm_sub_rev] at h2
  change 1 / 10 ≤ vecNorm (i.1 - x)
  linarith only [h1, h2, hi, hx]

theorem cellFinite_shotEntry (i : Vec d × Fin 2 × Fin d × Fin d) :
    CellFinite cellPoint (shotEntry i) :=
  cellFinite_cellPoint fun _ _ _ hx ↦ shotEntry_eq_zero_of_norm le_rfl hx

theorem continuous_pointSum_shotEntry (η : ShotConfig d) (s : Fin 2) (a b : Fin d) :
    Continuous fun y ↦ pointSum cellPoint (shotEntry (y, s, a, b)) η := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  obtain ⟨t, ht⟩ := (cellFinite_cellPoint (σ := Fin 2) (E := Mat d) (d := d)
    (f := fun p ↦ if ‖p.2.1‖ < ‖y₀‖ + 1 + 1 then (1 : ℝ) else 0) (R := ‖y₀‖ + 1 + 1)
    fun _ x _ hx ↦ ite_eq_right (not_lt.2 hx)).exists_finset
  have hsum : ∀ᶠ y in nhds y₀, pointSum cellPoint (shotEntry (y, s, a, b)) η =
      ∑ c ∈ t, ∑ k ∈ Finset.range (η c).1, shotEntry (y, s, a, b) (cellPoint c ((η c).2 k)) := by
    filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
    refine pointSum_eq_sum (fun c hc u ↦ ?_) η
    have h1 : ‖y₀‖ + 1 + 1 ≤ ‖(cellPoint c u).2.1‖ := by
      by_contra h
      have := ht c hc u
      rw [ite_eq_left (not_le.1 h)] at this
      exact one_ne_zero this
    refine shotEntry_eq_zero_of_norm (R := ‖y₀‖ + 1) ?_ h1
    have := norm_le_norm_add_norm_sub' y y₀
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith only [this, hy]
  refine ContinuousAt.congr (Continuous.continuousAt ?_) (hsum.mono fun _ h ↦ h.symm)
  refine continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
  simp only [shotEntry]
  split_ifs
  · exact (continuous_spreadKernel.comp (continuous_id.sub continuous_const)).mul continuous_const
  · exact continuous_const

/-- The shot noise: the sum of the matrices `β(y - x) E` over the points `(x, E)` of each
species. -/
@[expose] noncomputable def shotField (η : ShotConfig d) : NoiseField d :=
  ⟨fun y s ↦ Matrix.of fun a b ↦ pointSum cellPoint (shotEntry (y, s, a, b)) η,
    continuous_pi fun s ↦ continuous_pi fun a ↦ continuous_pi fun b ↦
      continuous_pointSum_shotEntry η s a b⟩

theorem shotField_apply (η : ShotConfig d) (y : Vec d) (s : Fin 2) (a b : Fin d) :
    (shotField η).1 y s a b = pointSum cellPoint (shotEntry (y, s, a, b)) η := rfl

/-- A map into the noise fields is measurable if all entries of all values are. -/
theorem measurable_noiseField {Ω : Type*} [MeasurableSpace Ω] {F : Ω → NoiseField d}
    (hF : ∀ y s a b, Measurable fun η ↦ (F η).1 y s a b) : Measurable F :=
  Measurable.subtype_mk (f := fun η ↦ (F η).1) (measurable_pi_iff.2 fun y ↦ measurable_pi_iff.2
    fun s ↦ Measurable.of_eval_matrix _ fun a b ↦ hF y s a b)

theorem measurable_shotField : Measurable (shotField : ShotConfig d → NoiseField d) :=
  measurable_noiseField fun _ _ _ _ ↦
    measurable_pointSum measurable_cellPoint (measurable_shotEntry _) (cellFinite_shotEntry _)

/-- The shell made of a configuration: `A Δφ * (clip h_light + amp clip h_heavy)`. -/
@[expose] noncomputable def bumpShell (A amp : ℝ) (η : ShotConfig d) : ShellField d :=
  clipShell A amp (shotField η)

theorem measurable_bumpShell (A amp : ℝ) :
    Measurable (bumpShell A amp : ShotConfig d → ShellField d) :=
  (measurable_clipShell A amp).comp measurable_shotField

/-- The law of the shell `bumpShell A amp` under the noise with heavy intensity `lam₂`. -/
@[expose] noncomputable def bumpLaw (d : ℕ) (A amp : ℝ) (lam₂ : ℝ≥0) :
    ProbabilityMeasure (ShellField d) :=
  ⟨(shotNoise d lam₂).map (bumpShell A amp),
    (Measure.isProbabilityMeasure_map_iff (measurable_bumpShell A amp).aemeasurable).2
      inferInstance⟩

/-- The cells of the box `[-2,2)^d`, for both species. -/
@[expose] def boxCells (d : ℕ) : Finset (Fin 2 × (Fin d → ℤ)) :=
  Finset.univ ×ˢ Fintype.piFinset fun _ ↦ Finset.Ico (-2) 2

theorem card_boxCells (d : ℕ) : (boxCells d).card = 2 * 4 ^ d := by
  simp [boxCells]

/-- The configuration without its points in the box `[-2,2)^d`. -/
@[expose] noncomputable def removeBox (η : ShotConfig d) : ShotConfig d :=
  removeCells (boxCells d : Set (Fin 2 × (Fin d → ℤ))) η

end QuenchedIntermittency.ShellGrowth
