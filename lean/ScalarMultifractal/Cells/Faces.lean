module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.isEnergyMeasure_properties
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Frozen.cubeCells_measurableSet
import ScalarMultifractal.Frozen.energyMeasureOf_apply

/-! # Null cell faces and the energy measures on cells (Section 2)

Source: `sections/01-setting.tex:13`: "Almost surely the boundaries of all cells are null for
`M_γ`, and `τ(D) > 0`". For the measures `τ` and `μ_ξ`, `ξ ∈ 𝕊^{d-1}`, of one realization at once:
they are carried by `D̄`, the faces of the cells of every scale are null, and `D` has positive
mass. Hence almost every point has a cell of every scale. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Cells

variable {d : ℕ}

/-- For a measure on `D̄`, if the faces of the cells contained in `D` are null then the faces of all
lattice cubes of all scales are null. -/
theorem faces_null_of_within {μ : Measure (Vec d)} (hD : μ (closure (cube 0 0))ᶜ = 0)
    (h : ∀ (n : ℤ) (z : Fin d → ℤ), cube (latticePt n z) n ⊆ cube 0 0 →
      μ (frontier (cube (latticePt n z) n)) = 0) (n : ℤ) (z : Fin d → ℤ) :
    μ (frontier (cube (latticePt n z) n)) = 0 := by
  have h0 (k : ℤ) : latticePt k (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  have hop (m : ℤ) (w : Fin d → ℤ) : frontier (cube (latticePt m w) m) =
      closure (cube (latticePt m w) m) \ cube (latticePt m w) m := (cube_isDomain _ _).1.frontier_eq
  obtain hn | hn := le_or_gt n 0
  · refine measure_mono_null (t := (closure (cube 0 0))ᶜ ∪ ⋃ Q ∈ cubeCells 0 0 n hn, frontier Q)
      (fun x hx ↦ ?_) (measure_union_null hD
        ((measure_biUnion_null_iff (cubeCells 0 0 n hn).countable_toSet).2 fun Q hQ ↦ ?_))
    · refine or_iff_not_imp_left.2 fun hxD ↦ ?_
      rw [Set.notMem_compl_iff, ← h0 0] at hxD
      obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.1 (closure_cube_subset_biUnion_closure 0 0 n hn hxD)
      refine Set.mem_biUnion hQ ?_
      obtain ⟨v, rfl, -⟩ := mem_cubeCells_iff_subset.1 hQ
      rw [hop] at hx ⊢
      exact ⟨hxQ, fun hv ↦ hx.2 (index_eq_of_mem_closure hx.1 hv ▸ hv)⟩
    · obtain ⟨w, rfl, hw⟩ := mem_cubeCells_iff_subset.1 hQ
      exact h n w (by rwa [h0] at hw)
  · refine measure_mono_null (t := (closure (cube 0 0))ᶜ) (fun x hx hxD ↦ ?_) hD
    have hx0 : x ∈ cube (latticePt n (0 : Fin d → ℤ)) n := by
      rw [Dimension.closure_cube_eq, Metric.mem_closedBall] at hxD
      rw [h0, Dimension.cube_eq_ball, Metric.mem_ball]
      exact hxD.trans_lt (div_lt_div_of_pos_right
        (zpow_lt_zpow_right₀ (by norm_num) hn) two_pos)
    rw [hop] at hx
    exact hx.2 (index_eq_of_mem_closure hx.1 hx0 ▸ hx0)

/-- If all faces are null, almost every point lies in an open cell of every scale. -/
theorem ae_exists_mem_cube {μ : Measure (Vec d)}
    (h : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) :
    ∀ᵐ x ∂μ, ∀ n : ℤ, ∃ z : Fin d → ℤ, x ∈ cube (latticePt n z) n := by
  have h' : ∀ᵐ x ∂μ, ∀ (n : ℤ) (z : Fin d → ℤ), x ∉ frontier (cube (latticePt n z) n) :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun z ↦ measure_eq_zero_iff_ae_notMem.1 (h n z)
  filter_upwards [h'] with x hx n using exists_mem_cube_of_notMem_frontier (hx n)

/-- `μ_tr(E) = tr M(E)` for a Borel set `E` of the closure of `A_*`, in particular for its cells. -/
theorem centralTraceMeasure_apply [NeZero d] {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E)
    (hs : E ⊆ closure (cube 0 (-2))) :
    centralTraceMeasure A hA E = energyCellMass none A E := by
  rw [centralTraceMeasure, Measure.restrict_eq_self _ hs]
  exact energyMeasureOf_apply none hA hE

/-- `E_N(q)` of the measure `τ` or `μ_ξ` is `E_N(q)` of the cell masses `tr M(Q)` or `ξ·M(Q)ξ`. -/
theorem cellDensityAvg_energyMeasureOf (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (q : ℝ)
    (hq : 0 < q) (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    cellDensityAvg (energyMeasureOf s A hA) q hq z k n h =
      cellDensityAvg (energyCellMass s A) q hq z k n h := by
  unfold cellDensityAvg
  congr 1
  exact Finset.sum_congr rfl fun Q hQ ↦ by
    rw [energyMeasureOf_apply s hA (cubeCells_measurableSet z k n h Q hQ)]

/-- `τ` and `μ_ξ` vanish on the Borel sets on which the matrix measure vanishes. -/
theorem energyMeasureOf_eq_zero (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    {E : Set (Vec d)} (hE : MeasurableSet E) (h : A E = 0) : energyMeasureOf s A hA E = 0 := by
  rw [energyMeasureOf_apply s hA hE]
  cases s <;> simp [energyCellMass, h, vecDot, matVecMul]

/-- `τ` and `μ_ξ` are positive on the Borel sets on which the matrix measure is positive definite. -/
theorem energyMeasureOf_pos [NeZero d] (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    {E : Set (Vec d)} (hE : MeasurableSet E) (h : (A E).PosDef) : 0 < energyMeasureOf s A hA E := by
  rw [energyMeasureOf_apply s hA hE]
  cases s with
  | none => exact ENNReal.ofReal_pos.2 h.trace_pos
  | some ξ =>
    have h0 : ξ.1 ≠ 0 := by
      intro h0
      have := ξ.2
      simp [h0, Book.Ch02.vecNorm] at this
    exact ENNReal.ofReal_pos.2 (h.dotProduct_mulVec_pos h0)

/-- One realization: the conclusion of `exists_ae_energyMeasureOf_faces` from clause 1, the second half
of clause 2 and clause 4 of IF's `isEnergyMeasure_properties`. -/
private theorem ae_energyMeasureOf_faces (M : ABKModel d)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (hfr : ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ closure (cube 0 0) →
      ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (Metric.ball c r)) = 0)
    (hpos : ∀ᵐ ω ∂M.P.toMeasure, (μ ω (cube 0 0)).PosDef) :
    ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        energyMeasureOf s (μ ω) hA (closure (cube 0 0))ᶜ = 0 ∧
        (∀ (n : ℤ) (z : Fin d → ℤ),
          energyMeasureOf s (μ ω) hA (frontier (cube (latticePt n z) n)) = 0) ∧
        0 < energyMeasureOf s (μ ω) hA (cube 0 0) := by
  have := neZero_of_model M
  have hcell : ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (z : Fin d → ℤ),
      cube (latticePt n z) n ⊆ cube 0 0 → μ ω (frontier (cube (latticePt n z) n)) = 0 := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun z ↦ ?_
    by_cases hb : cube (latticePt n z) n ⊆ cube 0 0
    · have hb' := hb.trans subset_closure
      rw [Dimension.cube_eq_ball] at hb' ⊢
      exact (hfr _ _ (by positivity) hb').mono fun _ hω _ ↦ hω
    · exact ae_of_all _ fun _ hc ↦ absurd hc hb
  filter_upwards [hpsd, hcell, hpos] with ω hA hc hp
  refine ⟨hA, fun s ↦ ?_⟩
  have hD : energyMeasureOf s (μ ω) hA (closure (cube 0 0))ᶜ = 0 := by
    have hm : MeasurableSet (closure (cube (0 : Vec d) 0))ᶜ := isClosed_closure.measurableSet.compl
    refine energyMeasureOf_eq_zero s hA hm ?_
    rw [hμ.1 ω _ hm, Set.compl_inter_self, VectorMeasure.empty]
  exact ⟨hD, faces_null_of_within hD fun n z hz ↦
    energyMeasureOf_eq_zero s hA isClosed_frontier.measurableSet (hc n z hz),
    energyMeasureOf_pos s hA (measurableSet_cube _ _) hp⟩

/-- **The faces of all cells are null for all energy measures at once** (`sections/01-setting.tex:13`).
For `γ ≤ γ_A` (*The intermittent field*, Theorem 3.1(d)), on one event, for `μ = τ` and every `μ = μ_ξ`: `μ`
is carried by `D̄`, the faces of the cells of all scales are null, and `μ(D) > 0`. -/
theorem exists_ae_energyMeasureOf_faces (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          energyMeasureOf s (μ ω) hA (closure (cube 0 0))ᶜ = 0 ∧
          (∀ (n : ℤ) (z : Fin d → ℤ),
            energyMeasureOf s (μ ω) hA (frontier (cube (latticePt n z) n)) = 0) ∧
          0 < energyMeasureOf s (μ ω) hA (cube 0 0) := by
  obtain ⟨_, γA, -, hγA, h⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨hpsd, hfr, -, hpos, -⟩ := h γ hγ hle M hM hrot μ hμ
  exact ae_energyMeasureOf_faces M hμ hpsd (fun c r hr hb ↦ (hfr c r hr hb).2) hpos

end ScalarMultifractal.Cells
