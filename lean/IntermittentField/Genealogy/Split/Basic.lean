module

public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Genealogy.Descent.Point
public import IntermittentField.Limits.Convergence.MatSpace
public import IntermittentField.Limits.Convergence.TwoCopies
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Startup
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # The tuple of cell matrices of the points `u + r_i` (Lemma 9.2, `06:51`)

`gnsplitB M s n r u ω` is the tuple `(𝔹_{□_s, Q_i})_i` of the cell matrices of the cells `Q_i` of scales `n_i`
which contain the points `u + r_i`. It is a.e. measurable in `(u, ω)` for every `u`-law supported on
`{u + r_i ∈ □_{s-2}}`, and Step 1 of the proof of Lemma 9.2 (`06:60-64`) reduces the `L²` statement to the
convergence of the laws of one and two copies. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- The tuple of cell matrices `(𝔹_{□_s, Q_i})_{i < k}` of the cells `Q_i` of scales `n i` which contain the points
`u + r i`, for the shells `ω`. -/
@[expose] noncomputable def gnsplitB [NeZero d] (M : ABKModel d) (s : ℤ) {k : ℕ} (n : Fin k → ℤ)
    (r : Fin k → Vec d) (u : Vec d) (ω : ℤ → ShellField d) : Fin k → Mat d := fun i ↦
  cubeMatrix M.nu_pos s 0 (cube (latticePt (n i) (cellOf (n i) (u + r i))) (n i)) ω

/-- The cell of the lattice point `3^n z` has index `z`. -/
theorem gnsplit_cellOf_latticePt (n : ℤ) (z : Fin d → ℤ) : cellOf n (latticePt n z) = z := by
  funext i
  have h3 : (3 : ℝ) ^ n ≠ 0 := (zpow_pos (by norm_num) n).ne'
  simp only [cellOf, latticePt, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_cancel_left₀ _ h3]
  exact round_intCast _

/-- The cube `x + □_l` is measurable. -/
theorem gnsplit_measurableSet_cube (x : Vec d) (l : ℤ) : MeasurableSet (cube x l) :=
  measurableSet_cube x l

/-- `□_{l} ⊆ □_{l'}` for `l ≤ l'` (cubes centred at `0`). -/
theorem gnsplit_cube_mono {l l' : ℤ} (h : l ≤ l') : cube (0 : Vec d) l ⊆ cube 0 l' :=
  TwoLevel.chainA_cube_subset 0 h

/-- A family of maps indexed by the cells, a.e. measurable on a set `S` of cells and evaluated at the cell of
`u + r` (which lies in `S` for a.e. `u`), is a.e. measurable in `(u, ω)`. -/
theorem gnsplit_aemeasurable_cellOf {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    {P : Measure Ω} [SFinite P] (μ : Measure (Vec d)) [SFinite μ] (n : ℤ) (r : Vec d) {S : Set (Fin d → ℤ)}
    (G : (Fin d → ℤ) → Ω → E) (hG : ∀ z ∈ S, AEMeasurable (G z) P) (hr : ∀ᵐ u ∂μ, cellOf n (u + r) ∈ S) :
    AEMeasurable (fun p : Vec d × Ω ↦ G (cellOf n (p.1 + r)) p.2) (μ.prod P) := by
  classical
  have hmeas : ∀ z, AEMeasurable (fun ω ↦ if z ∈ S then G z ω else 0) P := fun z ↦ by
    by_cases hz : z ∈ S
    · simpa only [hz, ite_true] using hG z hz
    · simp only [hz, ite_false]; exact aemeasurable_const
  choose G' hG'm hG'e using hmeas
  have hH : Measurable fun p : Vec d × Ω ↦ G' (cellOf n (p.1 + r)) p.2 := by
    have h1 : Measurable fun q : (Fin d → ℤ) × Ω ↦ G' q.1 q.2 := measurable_from_prod_countable_right hG'm
    exact h1.comp (((gndesc_measurable_cellOf n).comp (measurable_fst.add_const _)).prodMk measurable_snd)
  refine hH.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 hG'e),
    Measure.quasiMeasurePreserving_fst.ae hr] with p h2 h3
  rw [← h2, ite_eq_left h3]

/-- The cell tuple is a.e. measurable in `(u, ω)`, if `u + r_i ∈ □_{s-2}` for a.e. `u`. -/
theorem gnsplitB_aemeasurable [NeZero d] (M : ABKModel d) {s : ℤ} {k : ℕ} {n : Fin k → ℤ}
    (hn : ∀ i, n i ≤ s - 2) (r : Fin k → Vec d) (μ : Measure (Vec d)) [SFinite μ]
    (hr : ∀ i, ∀ᵐ u ∂μ, u + r i ∈ cube (0 : Vec d) (s - 2)) :
    AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ gnsplitB M s n r p.1 p.2)
      (μ.prod M.P.toMeasure) := by
  refine aemeasurable_pi_iff.2 fun i ↦ gnsplit_aemeasurable_cellOf μ (n i) (r i) (S := cellIndex d (n i) s)
    (fun z ω ↦ cubeMatrix M.nu_pos s 0 (cube (latticePt (n i) z) (n i)) ω) (fun z hz ↦ ?_) ?_
  · refine gndesc_aemeasurable_cubeMatrix M s 0 (measurableSet_cube _ _) ?_
    rw [← gndesc_cellIndex_eq (by linarith [hn i] : n i ≤ s)] at hz
    exact hz
  · filter_upwards [hr i] with u hu
    exact gndesc_cellOf_mem (by linarith [hn i]) (gnsplit_cube_mono (by omega) hu)

/-- **Step 1 of Lemma 9.2** (`06:60-64`). If the law of the cell tuple tends to `π` and the law of the pair of
cell tuples (same points, independent copies of the shells) to `π ⊗ π`, then `E |π_U f - π f|² → 0`. -/
theorem gnsplit_l2_of_laws [NeZero d] {k : ℕ} (M : ℕ → ABKModel d) (s : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (r : ℕ → Fin k → Vec d) (μ : ℕ → Measure (Vec d)) [∀ N, IsProbabilityMeasure (μ N)]
    (hn : ∀ N i, n N i ≤ s N - 2) (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube (0 : Vec d) (s N - 2))
    (π : Measure (Fin k → Mat d)) [IsProbabilityMeasure π]
    (h₁ : ∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦
      ∫ u, ∫ ω, g (gnsplitB (M N) (s N) (n N) (r N) u ω) ∂(M N).P.toMeasure ∂μ N) atTop
      (𝓝 (∫ x, g x ∂π)))
    (h₂ : ∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦
      ∫ u, ∫ ω, ∫ ω', g (gnsplitB (M N) (s N) (n N) (r N) u ω, gnsplitB (M N) (s N) (n N) (r N) u ω')
        ∂(M N).P.toMeasure ∂(M N).P.toMeasure ∂μ N) atTop (𝓝 (∫ z, g z ∂π.prod π)))
    (f : (Fin k → Mat d) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ u, (∫ ω, f (gnsplitB (M N) (s N) (n N) (r N) u ω) ∂(M N).P.toMeasure -
      ∫ x, f x ∂π) ^ 2 ∂μ N) atTop (𝓝 0) :=
  cvlaw_l2_of_twoCopies (Θ := fun _ ↦ Vec d) (Ω := fun _ ↦ ℤ → ShellField d) μ
    (fun N ↦ (M N).P.toMeasure) (fun N u ω ↦ gnsplitB (M N) (s N) (n N) (r N) u ω)
    (fun N ↦ gnsplitB_aemeasurable (M N) (hn N) (r N) (μ N) (hr N)) π h₁ h₂ f

end IntermittentField
