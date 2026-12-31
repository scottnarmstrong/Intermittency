module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Root.Defs.Expansion
import IntermittentField.Block.Objects.Measurable

/-! # Averages over cells and expectations

Expectations of cell averages are averages of expectations, for the sums `cellAvg` and `pairCellAvg` of AZ;
and a cube matrix is a.e. measurable.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Cube matrices on measurable subcubes are a.e. measurable in the shells. -/
theorem gndesc_aemeasurable_cubeMatrix (M : ABKModel d) [NeZero d] (s : ℤ) (x : Vec d)
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hQV : Q ⊆ cube x s) :
    AEMeasurable (cubeMatrix M.nu_pos s x Q) M.P.toMeasure := by
  have h := Measurable.mono (bkobj_measurable_cubeMatrix_sigmaLE M s x hQ hQV)
    (Root.sigmaLE_le_completedSigma M s _) le_rfl
  refine aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦ ?_
  have h' : NullMeasurable (fun ω ↦ cubeMatrix M.nu_pos s x Q ω a b) M.P.toMeasure :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)
  exact h'.aemeasurable

/-- The expectation of an average over a finite index set is the average of the expectations. -/
theorem gndesc_lintegral_avg {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ι → Ω → ℝ) (hF : ∀ i, AEMeasurable (F i) μ) (hn : ∀ i ω, 0 ≤ F i ω) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i, F i ω) / Fintype.card ι) ∂μ =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal (F i ω) ∂μ := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    simp_rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hn i _,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm _ (_ : ℝ≥0∞)⁻¹]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum' _ fun i _ ↦ (hF i).ennreal_ofReal]

/-- The expectation of an average over a finite set of cells is the average of the expectations. -/
theorem gndesc_lintegral_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (F : S → Ω → ℝ) (hF : ∀ y, AEMeasurable (F y) μ)
    (hn : ∀ y ω, 0 ≤ F y ω) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ F y ω) ∂μ =
      (Nat.card S : ℝ≥0∞)⁻¹ * ∑ᶠ y : S, ∫⁻ ω, ENNReal.ofReal (F y ω) ∂μ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  have h := gndesc_lintegral_avg F hF hn
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact h

/-- The expectation of a pair-cell average is the average of the expectations. -/
theorem gndesc_lintegral_pairCellAvg {n L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → ℝ)
    (hF : ∀ i y, AEMeasurable (F i y) μ) (hn : ∀ i y ω, 0 ≤ F i y ω) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ F i y ω) ∂μ =
      (Nat.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) : ℝ≥0∞)⁻¹ *
        ∑ᶠ iy : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1),
          ∫⁻ ω, ENNReal.ofReal (F iy.1 iy.2 ω) ∂μ := by
  have := Proof.finite_pairCellSigma d n L' L m
  let := Fintype.ofFinite (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  have hpt : ∀ ω, pairCellAvg (fun i y ↦ F i y ω) =
      (∑ iy : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1), F iy.1 iy.2 ω) /
        Fintype.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :=
    fun ω ↦ Proof.pairCellAvg_eq_sum
  simp only [hpt, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact gndesc_lintegral_avg (ι := Σ i : pairIndex d n L' L m, pairCells d n L' i.1) (μ := μ)
    (fun iy ω ↦ F iy.1 iy.2 ω) (fun iy ↦ hF iy.1 iy.2) fun iy ω ↦ hn iy.1 iy.2 ω

/-- A pair-cell average of a.e. measurable functions is a.e. measurable. -/
theorem gndesc_aemeasurable_pairCellAvg {n L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → ℝ}
    (hF : ∀ i y, AEMeasurable (F i y) μ) : AEMeasurable (fun ω ↦ pairCellAvg fun i y ↦ F i y ω) μ := by
  have := Proof.finite_pairCellSigma d n L' L m
  let := Fintype.ofFinite (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  have hpt : ∀ ω, pairCellAvg (fun i y ↦ F i y ω) =
      (∑ iy : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1), F iy.1 iy.2 ω) /
        Fintype.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :=
    fun ω ↦ Proof.pairCellAvg_eq_sum
  simp only [hpt]
  refine AEMeasurable.div_const ?_ _
  exact Finset.aemeasurable_fun_sum Finset.univ fun iy _ ↦ hF iy.1 iy.2

/-- An average over a finite index set is monotone. -/
theorem gndesc_cellAvg_mono {S : Set (Fin d → ℤ)} (hS : S.Finite) {f g : S → ℝ}
    (h : ∀ y, f y ≤ g y) : cellAvg S f ≤ cellAvg S g := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ h y) (Nat.cast_nonneg _)

/-- An average over a finite index set commutes with finite sums. -/
theorem gndesc_cellAvg_sum {S : Set (Fin d → ℤ)} (hS : S.Finite) {ι : Type*} (s : Finset ι)
    (f : ι → S → ℝ) : cellAvg S (fun y ↦ ∑ a ∈ s, f a y) = ∑ a ∈ s, cellAvg S (f a) := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- An average over a finite index set commutes with multiplication by a constant. -/
theorem gndesc_cellAvg_const_mul {S : Set (Fin d → ℤ)} (hS : S.Finite) (c : ℝ) (f : S → ℝ) :
    cellAvg S (fun y ↦ c * f y) = c * cellAvg S f := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc]

/-- An average over a finite index set of a.e. measurable functions is a.e. measurable. -/
theorem gndesc_aemeasurable_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) {F : S → Ω → ℝ} (hF : ∀ y, AEMeasurable (F y) μ) :
    AEMeasurable (fun ω ↦ cellAvg S fun y ↦ F y ω) μ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact (Finset.aemeasurable_fun_sum _ fun y _ ↦ hF y).div_const _

/-- `B ↦ |Bᵗ e|` is continuous. -/
theorem gndesc_continuous_vecNorm_transpose (e : Vec d) :
    Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul (matTranspose B) e) := by
  unfold Book.Ch02.vecNorm matVecMul matTranspose
  fun_prop

/-- A cell `Q_y` of scale `n` with `y - x ∈ 𝒞_n(□_{s-2})` is a measurable subset of `x + □_s`. -/
theorem gndesc_cell_subset {n s : ℤ} (hn : n + 2 ≤ s) {x y : Fin d → ℤ}
    (hy : y - x ∈ cellIndex d n (s - 2)) :
    MeasurableSet (cube (latticePt n y) n) ∧ cube (latticePt n y) n ⊆ cube (latticePt n x) s := by
  obtain ⟨hm, hsub, -⟩ := subcube_subset_cube (n := n) (k := n + 2) (k' := n) (l := s)
    (by omega) hn (v := y) (x := x) ⟨fun i ↦ by simp, hy⟩
  exact ⟨hm, hsub⟩

end IntermittentField
