module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Noise
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Function.Floor

/-! # Unit cells of marked points in space

The point space is `σ × ℝ^d × E`: a species, a position and a mark. The cells are the species and
the unit cubes `n + [0,1)^d`; the local variable is a uniform point of the unit cube and an
independent mark of law `μ`. The intensity is the species weight times Lebesgue measure times
`μ`, so every map which preserves `Lebesgue ⊗ μ` preserves it. -/

public section

open MeasureTheory
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {σ E : Type*} {d : ℕ}

/-- The point of the cell `(s, n)` with local variable `(u, e)`. The fractional part places it in
the cube `n + [0,1)^d` for every value of `u`. -/
@[expose] noncomputable def cellPoint (c : σ × (Fin d → ℤ)) (y : (Fin d → ℝ) × E) :
    σ × (Fin d → ℝ) × E :=
  (c.1, fun i ↦ c.2 i + Int.fract (y.1 i), y.2)

theorem floor_cellPoint (c : σ × (Fin d → ℤ)) (y : (Fin d → ℝ) × E) (i : Fin d) :
    ⌊(cellPoint c y).2.1 i⌋ = c.2 i := by
  simp [cellPoint]

/-- A function of the marked points whose support is bounded in space lives on finitely many
cells. -/
theorem cellFinite_cellPoint [Finite σ] {V : Type*} [Zero V] {f : σ × (Fin d → ℝ) × E → V} {R : ℝ}
    (hf : ∀ s x e, R ≤ ‖x‖ → f (s, x, e) = 0) : CellFinite cellPoint f := by
  refine ((Set.finite_univ (α := σ)).prod
    (Set.Finite.pi' fun _ : Fin d ↦ Set.finite_Icc (-⌈R⌉ - 1) ⌈R⌉)).subset ?_
  rintro ⟨s, n⟩ ⟨y, hy⟩
  have hx : ‖(cellPoint (s, n) y).2.1‖ < R := not_le.1 fun h ↦ hy (hf _ _ _ h)
  have hi (i : Fin d) : -⌈R⌉ - 1 ≤ n i ∧ n i ≤ ⌈R⌉ := by
    have h := abs_lt.1 ((norm_le_pi_norm (cellPoint (s, n) y).2.1 i).trans_lt hx)
    have h1 : (cellPoint (s, n) y).2.1 i = n i + Int.fract (y.1 i) := rfl
    have h2 := Int.fract_nonneg (y.1 i)
    have h3 := Int.fract_lt_one (y.1 i)
    have h4 := Int.le_ceil R
    rw [h1] at h
    constructor
    · have : (-⌈R⌉ - 1 : ℝ) < n i := by linarith only [h.1, h3, h4]
      exact_mod_cast this.le
    · have : (n i : ℝ) < ⌈R⌉ := by linarith only [h.2, h2, h4]
      exact_mod_cast this.le
  exact ⟨Set.mem_univ _, hi⟩

variable [MeasurableSpace σ] [MeasurableSpace E]

theorem measurable_cellPoint (c : σ × (Fin d → ℤ)) :
    Measurable (cellPoint c : (Fin d → ℝ) × E → σ × (Fin d → ℝ) × E) := by
  have (i : Fin d) : Measurable fun y : (Fin d → ℝ) × E ↦ Int.fract (y.1 i) :=
    measurable_fract.comp ((measurable_pi_apply i).comp measurable_fst)
  unfold cellPoint
  fun_prop

/-- The uniform law on the unit cube. -/
@[expose] noncomputable def cubeUniform (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (Set.univ.pi fun _ ↦ Set.Ico 0 1)

instance (d : ℕ) : IsProbabilityMeasure (cubeUniform d) := by
  refine ⟨?_⟩
  rw [cubeUniform, Measure.restrict_apply_univ, volume_pi_pi]
  simp

private theorem measurableSet_floorCell (n : Fin d → ℤ) :
    MeasurableSet {x : Fin d → ℝ | (fun i ↦ ⌊x i⌋) = n} :=
  measurableSet_eq_fun (measurable_pi_iff.2 fun i ↦ Int.measurable_floor.comp
    (measurable_pi_apply i)) measurable_const

private theorem measurable_shift_fract (n : Fin d → ℤ) :
    Measurable fun (u : Fin d → ℝ) i ↦ (n i : ℝ) + Int.fract (u i) :=
  measurable_pi_iff.2 fun i ↦
    (measurable_fract.comp (measurable_pi_apply i)).const_add _

private theorem map_cubeUniform (n : Fin d → ℤ) :
    (cubeUniform d).map (fun u i ↦ (n i : ℝ) + Int.fract (u i)) =
      volume.restrict {x : Fin d → ℝ | (fun i ↦ ⌊x i⌋) = n} := by
  have hset : (Set.univ.pi fun _ ↦ Set.Ico 0 1 : Set (Fin d → ℝ)) =
      (fun u i ↦ (n i : ℝ) + u i) ⁻¹' {x : Fin d → ℝ | (fun i ↦ ⌊x i⌋) = n} := by
    ext u
    simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_ofPred_eq, funext_iff,
      Int.floor_intCast_add, add_eq_left, Int.floor_eq_zero_iff]
  have hae : (fun (u : Fin d → ℝ) i ↦ (n i : ℝ) + Int.fract (u i)) =ᵐ[cubeUniform d]
      fun u i ↦ (n i : ℝ) + u i := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)] with u hu
    exact funext fun i ↦ by rw [Int.fract_eq_self.2 (hu i trivial)]
  rw [Measure.map_congr hae, cubeUniform, hset]
  exact ((measurePreserving_add_left volume (fun i ↦ (n i : ℝ))).restrict_preimage
    (measurableSet_floorCell n)).map_eq

private theorem sum_restrict_floor (d : ℕ) :
    Measure.sum (fun n : Fin d → ℤ ↦
      (volume : Measure (Fin d → ℝ)).restrict {x | (fun i ↦ ⌊x i⌋) = n}) = volume := by
  rw [← Measure.restrict_iUnion, ← Set.ofPred_exists]
  · simp
  · exact fun m n hmn ↦ Set.disjoint_left.2 fun x hx hx' ↦ hmn (hx.symm.trans hx')
  · exact measurableSet_floorCell

/-- The intensity of the cloud is species weight times Lebesgue measure times mark law. -/
theorem intensity_cellPoint [Countable σ] (lam : σ → ℝ≥0) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    intensity (cellPoint (d := d)) (fun c ↦ lam c.1) ((cubeUniform d).prod μ) =
      (Measure.sum fun s ↦ lam s • Measure.dirac s).prod (volume.prod μ) := by
  have hcell (c : σ × (Fin d → ℤ)) : ((cubeUniform d).prod μ).map (cellPoint c) =
      (Measure.dirac c.1).prod ((volume.restrict {x | (fun i ↦ ⌊x i⌋) = c.2}).prod μ) := by
    rw [← map_cubeUniform, Measure.dirac_prod]
    conv_rhs => rw [← Measure.map_id (μ := μ)]
    rw [Measure.map_prod_map _ _ (measurable_shift_fract c.2) measurable_id,
      Measure.map_map measurable_prodMk_left
        ((measurable_shift_fract c.2).prodMap measurable_id)]
    rfl
  have hvol : volume.prod μ = Measure.sum fun n : Fin d → ℤ ↦
      ((volume : Measure (Fin d → ℝ)).restrict {x | (fun i ↦ ⌊x i⌋) = n}).prod μ := by
    rw [← Measure.prod_sum_left, sum_restrict_floor]
  rw [intensity, hvol, Measure.prod_sum]
  congr 1
  funext c
  rw [hcell, Measure.prod_smul_left]

/-- A map of positions and marks which preserves Lebesgue measure times the mark law, applied to
the points of every species, preserves the intensity. -/
theorem measurePreserving_intensity [Countable σ] (lam : σ → ℝ≥0) (μ : Measure E)
    [IsProbabilityMeasure μ] {T : (Fin d → ℝ) × E → (Fin d → ℝ) × E}
    (hT : MeasurePreserving T (volume.prod μ) (volume.prod μ)) :
    MeasurePreserving (Prod.map id T)
      (intensity (cellPoint (d := d)) (fun c : σ × _ ↦ lam c.1) ((cubeUniform d).prod μ))
      (intensity cellPoint (fun c ↦ lam c.1) ((cubeUniform d).prod μ)) := by
  rw [intensity_cellPoint]
  exact (MeasurePreserving.id _).prod hT

end QuenchedIntermittency.ShellGrowth
