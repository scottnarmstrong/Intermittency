module

public import AZCondensed.Frozen.Defs.firstVariation
public import AZCondensed.Frozen.Defs.observationTilt
public import Algsuperdiff.Section4.Support.Events
public import AZCondensed.Slopes.BandRowA.Trace
import AZCondensed.Slopes.BandRowB.CovarianceHolder
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Slopes.BandRowB.CellMatrixBounds
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Induction.Step.FiniteAverages
import AZCondensed.Prelim.Grid.Partition
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Pairing with the fine observation matrix and averaging first-variation errors. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

variable {d : ℕ}

theorem band_row_observation_pairing_eq_latticeAverage
    (M : ABKModel d) (n c : ℤ) (hc : n + 2 ≤ c) (e' z : Vec d) (obs : Observation d n)
    (p : ℝ) (ω : ℤ → ShellField d) (B : Mat d) :
    (∑ i : Fin d, ∑ j : Fin d, B i j * observationMatrix M n e' obs p z c ω i j) =
      latticeAverage z n (c - 2) (fun y ↦
        let v := observationVector M n e' obs z c y ω
        vecDot (vecNorm v ^ (p - 2) • v) (matVecMul B.transpose v)) := by
  classical
  have hf : (cellIndex d n (c - 2)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega)]; positivity)
  have he (v : Vec d) :
      vecDot (vecNorm v ^ (p - 2) • v) (matVecMul B.transpose v) =
        ∑ i : Fin d, ∑ j : Fin d, B i j * powerRankOne p v i j := by
    change (vecNorm v ^ (p - 2) • v) ⬝ᵥ B.transpose.mulVec v = _
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [powerRankOne, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      ring
  simp only [observationMatrix_eq_latticeAverage, he, latticeAverage,
    finsum_mem_eq_finite_toFinset_sum _ hf, ← mul_div_assoc, Finset.mul_sum]
  simp only [← Finset.sum_div]
  congr 1
  let f (i j : Fin d) (k : Fin d → ℤ) :=
    B i j * powerRankOne p (observationVector M n e' obs z c (z + triadicLatticePoint n k) ω) i j
  change (∑ i, ∑ j, ∑ k ∈ hf.toFinset, f i j k) = ∑ k ∈ hf.toFinset, ∑ i, ∑ j, f i j k
  calc
    _ = ∑ i, ∑ k ∈ hf.toFinset, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Finite weighted slope variance makes the Frobenius observation pairing integrable. -/
theorem band_row_integrable_observation_pairing (M : ABKModel d) (n c : ℤ)
    (hc : n + 2 ≤ c) (e' z : Vec d) (obs : Observation d n) (p : ℝ) (hp : 2 ≤ p)
    (A : (ℤ → ShellField d) → Mat d) (hA : AEMeasurable A M.P.toMeasure)
    (hη : ∀ j ∈ cellIndex d n (c - 2),
      Measurable (observationVector M n e' obs z c (z + triadicLatticePoint n j)))
    (B : ℝ) (hB : 0 ≤ B) :
    let μ := M.P.toMeasure
    let s := (observationMoment M n e' obs p c 0).toReal
    let Z := observationTilt M n e' obs p z c
    let H := observationMatrix M n e' obs p z c
    0 < s → (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1 →
    (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal (matrixOperatorNorm (A ω))) ^ (2 : ℝ)
      ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B →
    Integrable (fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, A ω i j * H ω i j) μ := by
  intro μ s Z H hs hZ h₂
  have hHm : AEMeasurable H μ := by
    refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    simp only [H, observationMatrix_eq_latticeAverage]
    apply tilt_latticeAverage_aemeasurable (by omega)
    intro k hk
    have hv := hη k hk
    have hpow := (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp hv).pow_const (p - 2))
    have hprod := ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply j).comp hv)
    exact (hpow.mul hprod).aemeasurable
  have hn (ω : ℤ → ShellField d) : ‖H ω‖ ≤ Z ω * s := by
    have ht := (band_lattice_matrix_norm_trace (by omega : n ≤ c - 2) z hp
      (fun y ↦ observationVector M n e' obs z c y ω)).1
    rw [← observationMatrix_eq_latticeAverage M n e' obs p z c ω, trace_observationMatrix M n e' obs p hp z c hc] at ht
    exact ht.trans_eq (by change _ = _ / s * s; rw [div_mul_cancel₀ _ hs.ne'])
  have h₁ : (∫⁻ ω, ENNReal.ofReal ‖H ω‖ ∂μ) ≤ ENNReal.ofReal 1 * ENNReal.ofReal s := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Z ω * s) ∂μ :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hn ω)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul' hs.le]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hZ, ENNReal.ofReal_one]
  exact (integral_frobenius_pairing_le_weighted μ A H hA hHm (fun ω ↦ 1 + Z ω) s B 1
    hs.le hB zero_le_one
    (fun ω ↦ (hn ω).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hs.le))
    (by simpa only [matrixOperatorNorm_eq_l2_opNorm] using h₂) h₁).1

private theorem abs_band_row_latticeAverage_le {n c : ℤ} (hc : n ≤ c) (z : Vec d)
    (f : Vec d → ℝ) (A : ℝ) (hf : ∀ j ∈ cellIndex d n c, |f (z + triadicLatticePoint n j)| ≤ A) :
    |latticeAverage z n c f| ≤ A := by
  classical
  have hn : 0 < (cellIndex d n c).ncard := by rw [Prelim.ncard_cellIndex hc]; positivity
  have hf' := Set.finite_of_ncard_ne_zero hn.ne'
  simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hf',
    abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  refine (div_le_iff₀ (Nat.cast_pos.2 hn)).2 ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  exact (Finset.sum_le_sum (fun j hj ↦ hf j (hf'.mem_toFinset.1 hj))).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hf', mul_comm])

/-- Averaging the local first-variation errors over the two coarser grids
preserves the error bound and its integrability. -/
theorem band_row_integral_average_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {m L c : ℤ} (hcL : c ≤ L) (hLm : L ≤ m)
    (G : Vec d → Vec d → Ω → ℝ) (B : ℝ)
    (hG : ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      Integrable (G z z') μ ∧ |∫ ω, G z z' ω ∂μ| ≤ B) :
    let F (ω : Ω) := latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2)
      (fun z' ↦ G z z' ω))
    Integrable F μ ∧ |∫ ω, F ω ∂μ| ≤ B := by
  intro F
  have hI (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2)) :=
    Induction.integral_latticeAverage_growth (by omega : c - 2 ≤ L - 2)
      (triadicLatticePoint (L - 2) a) (G (triadicLatticePoint (L - 2) a))
      (fun b hb ↦ (hG a ha b hb).1)
  obtain ⟨hF, h⟩ := Induction.integral_latticeAverage_growth (by omega : L - 2 ≤ m - 2) (0 : Vec d)
    (fun z ω ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦ G z z' ω))
    (by simpa only [zero_add] using fun a ha ↦ (hI a ha).1)
  refine ⟨hF, ?_⟩
  rw [h]
  apply abs_band_row_latticeAverage_le (by omega)
  intro a ha
  rw [zero_add, (hI a ha).2]
  exact abs_band_row_latticeAverage_le (by omega) _ _ _ (fun b hb ↦ (hG a ha b hb).2)

/-- The arithmetic lattice average commutes with a finite sum. -/
private theorem band_row_latticeAverage_finsetSum {ι : Type*} {n c : ℤ} (hc : n ≤ c) (z : Vec d)
    (s : Finset ι) (G : ι → Vec d → ℝ) :
    latticeAverage z n c (fun y ↦ ∑ i ∈ s, G i y) = ∑ i ∈ s, latticeAverage z n c (G i) := by
  classical
  have hf : (cellIndex d n c).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hc]; positivity)
  simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Expanding the slope in a first-variation pairing expands the pairing
linearly, even when the radial coefficient varies across the fine grid. -/
theorem band_row_expand_slope_pairing {ι : Type*} {n c : ℤ} (hc : n ≤ c) (z : Vec d)
    (s : Finset ι) (D : Mat d) (U : ι → Mat d) (f v : Vec d → Vec d) :
    latticeAverage z n c (fun y ↦ vecDot (f y) (matVecMul (D + ∑ l ∈ s, U l).transpose (v y))) =
      latticeAverage z n c (fun y ↦ vecDot (f y) (matVecMul D.transpose (v y))) +
        ∑ l ∈ s, latticeAverage z n c (fun y ↦ vecDot (f y) (matVecMul (U l).transpose (v y))) := by
  have he (y : Vec d) : vecDot (f y) (matVecMul (D + ∑ l ∈ s, U l).transpose (v y)) =
      vecDot (f y) (matVecMul D.transpose (v y)) +
        ∑ l ∈ s, vecDot (f y) (matVecMul (U l).transpose (v y)) := by
    change f y ⬝ᵥ (D + ∑ l ∈ s, U l).transpose.mulVec (v y) = _
    simp only [Matrix.transpose_add, Matrix.transpose_sum, Matrix.add_mulVec, dotProduct_add,
      Matrix.sum_mulVec]
    exact congrArg (_ + ·) (dotProduct_sum _ _ _)
  simp_rw [he, tilt_latticeAverage_add hc, band_row_latticeAverage_finsetSum hc]

end AZCondensed.Slopes
