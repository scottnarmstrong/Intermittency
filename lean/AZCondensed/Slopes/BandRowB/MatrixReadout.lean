module

public import AZCondensed.Slopes.BandRowA.Trace
import AZCondensed.Slopes.BandRowB.CellMatrixBounds
import AZCondensed.Slopes.BandRowB.Range
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Prelim.Cubes.Geometry

/-! Entrywise arithmetic averages and integrability of the cell matrix. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Pointwise Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

/-- Each entry of the observation matrix is the arithmetic average
of the corresponding rank-one matrix entry. -/
theorem observationMatrix_eq_latticeAverage {d : ℕ} (M : ABKModel d)
    (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) :
    observationMatrix M n e' obs p z m ω = fun l i ↦
      latticeAverage z n (m - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs z m y ω) l i) := by
  let k := max n (m - 2)
  have hk : n ≤ k := le_max_left _ _
  have hf : (cellIndex d n k).Finite := Set.finite_of_ncard_ne_zero (by
    rw [Prelim.ncard_cellIndex hk]; positivity)
  have hs : cellIndex d n (m - 2) ⊆ cellIndex d n k := by
    intro b hb
    let x : Vec d := (3 : ℝ) ^ n • fun i ↦ (b i : ℝ)
    have hx : x ∈ cube 0 (m - 2) := by rw [cube, zero_vadd]; exact hb
    have hc : x ∈ cube 0 k := by
      rw [Prelim.mem_cube_iff_coord] at hx ⊢
      exact fun i ↦ (hx i).trans_le (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) (le_max_right n (m - 2))) (by norm_num))
    rw [cube, zero_vadd] at hc
    exact hc
  let := (hf.subset hs).fintype
  ext l i
  simp only [observationMatrix, latticeAverage, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype, div_eq_inv_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- At a lattice centre, the observation moment controls the mean norm of the matrix. -/
theorem lintegral_norm_observationMatrix_le {d : ℕ} (M : ABKModel d) (n m : ℤ)
    (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p) (e' : Vec d) (obs : Observation d n)
    (a : Fin d → ℤ) :
    let z : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (a i : ℝ)
    (∫⁻ ω, ENNReal.ofReal ‖observationMatrix M n e' obs p z m ω‖ ∂M.P.toMeasure) ≤
      observationMoment M n e' obs p m a := by
  intro z
  apply lintegral_mono
  intro ω
  simp only [observationMatrix_eq_latticeAverage]
  have h := band_lattice_matrix_norm_trace (by omega : n ≤ m - 2) z hp
    (fun y ↦ observationVector M n e' obs z m y ω)
  exact ENNReal.ofReal_le_ofReal (h.1.trans_eq h.2)

/-- The selected observation matrix is measurable in any sigma algebra
in which the cell and increment readouts on its lattice are measurable. -/
theorem measurable_observationMatrix_of_readouts {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p) (e' z : Vec d) (obs : Observation d n)
    (σ : MeasurableSpace (ℤ → ShellField d))
    (hObs : ∀ b : cellIndex d n (m - 2),
      let y : Vec d := z + (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
      @Measurable _ _ σ _ (observationVector M n e' none z m y) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
          @Measurable _ _ (σ.prod inferInstance) _
            (fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
              observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1)) :
    @Measurable _ _ σ _ (observationMatrix M n e' obs p z m) := by
  let : MeasurableSpace (ℤ → ShellField d) := σ
  have he : observationMatrix M n e' obs p z m = fun ω l i ↦
      latticeAverage z n (m - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs z m y ω) l i) :=
    funext (observationMatrix_eq_latticeAverage M n e' obs p z m)
  rw [he]
  apply measurable_band_cell_matrix n m hm p hp z (fun ω y ↦ observationVector M n e' obs z m y ω)
  intro b
  let y : Vec d := z + (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
  change Measurable (observationVector M n e' obs z m y)
  cases obs with
  | none => exact (hObs b).1
  | some rv =>
    let F (t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0}) :=
      observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.property.1, rv.property.2.1,
        t.2.2⟩) z m y t.1
    have hF : Measurable F := (hObs b).2 rv.val.1 ⟨rv.property.1, rv.property.2.1⟩
    let v : {v : Vec d // v ∈ cube 0 0} := ⟨rv.val.2, rv.property.2.2⟩
    have he : (fun ω : ℤ → ShellField d ↦ F (ω, v)) =
        observationVector M n e' (some rv) z m y := by
      rcases rv with ⟨⟨r, v⟩, hr⟩
      rfl
    rw [← he]
    exact hF.comp (measurable_id.prodMk measurable_const)

local instance bandReadoutMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

/-- A measurable observation matrix with finite observation moment is integrable. -/
theorem integrable_observationMatrix_of_moment_lt_top {d : ℕ} (M : ABKModel d) (n m : ℤ)
    (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p) (e' : Vec d) (obs : Observation d n)
    (a : Fin d → ℤ)
    (hS : observationMoment M n e' obs p m a < ⊤) :
    let z : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (a i : ℝ)
    let H := observationMatrix M n e' obs p z m
    AEMeasurable H M.P.toMeasure → Integrable H M.P.toMeasure := by
  intro z H hmeas
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  exact (lintegral_norm_observationMatrix_le M n m hm p hp e' obs a).trans_lt hS

end

end AZCondensed.Slopes
