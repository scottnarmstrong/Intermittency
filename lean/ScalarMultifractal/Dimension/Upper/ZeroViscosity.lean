module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.energyTensor
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Second.Rate.Bdd
import IntermittentField.Zero.Comparison.Energy
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Local.Setting.Objects
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.cubeCells_measurableSet
import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Moment

/-! # The fractional moments at viscosity zero (Lemma 5.7, Step 2)

Source: `sections/05-dimension.tex:284`. At `ν = 0` the density of the cell `P` is `τ(P)/|P|`. The average
`⨍_P (τ(P)/|P|)^q` over the cells of a cube of `D` is measurable with finite mean, its mean is nonincreasing in the
depth for `q ≤ 1`, and at a fixed depth a bound for the means at all small `ν > 0` passes to `ν = 0`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Pressure.Energy
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

variable {d : ℕ}

/-- The average over the cells of a lattice cube is measurable in the shells. -/
theorem measurable_cellDensityAvg_trace {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) {q : ℝ} (hq : 0 < q) (z : Fin d → ℤ) (k n : ℤ)
    (h : n ≤ k) :
    Measurable fun ω ↦ cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z k n h := by
  simp only [cellDensityAvg]
  refine (Finset.measurable_fun_sum _ fun Q hQ ↦ ?_).div_const _
  exact ((Pressure.Energy.measurable_energyCellMass hμ none (cubeCells_measurableSet z k n h Q hQ)).div_const _).pow_const _

/-- **Finite mean** of the average over the cells of a cube of `D`, at every order and depth, uniformly in the law. -/
theorem exists_lintegral_cellDensityAvg_trace_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ (q : ℝ) (hq : 0 < q), ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k), cube (latticePt k z) k ⊆ cube 0 0 →
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z k n h ∂M.P.toMeasure ≤
          ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ ^ q) * B := by
  obtain ⟨γ0, h0, H⟩ := Pressure.Energy.exists_energyCellMass_moment_le d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle q hq
  refine ⟨B, hB, fun M hM hrot μ hμ z k n h hD ↦ ?_⟩
  have hm (Q) (hQ : Q ∈ cubeCells z k n h) : Measurable fun ω ↦
      (ENNReal.ofReal (Matrix.trace (μ ω Q)) / volume Q) ^ q :=
    ((Pressure.Energy.measurable_energyCellMass hμ.2.1 none (cubeCells_measurableSet z k n h Q hQ)).div_const _).pow_const _
  simp only [cellDensityAvg, div_eq_mul_inv (∑ _ ∈ _, _)]
  rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ hm), lintegral_finsetSum' _ fun Q hQ ↦ (hm Q hQ).aemeasurable,
    ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul' ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun Q hQ ↦ ?_
  obtain ⟨w, rfl, hw⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
  exact HB M hM hrot μ hμ none (latticePt n w) n (hw.trans hD)

/-- **Monotonicity in the depth** of the mean, for `0 < q ≤ 1`. -/
theorem exists_lintegral_cellDensityAvg_trace_le_of_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (q : ℝ) (hq : 0 < q), q ≤ 1 → ∀ (z : Fin d → ℤ) (k j n : ℤ) (hj : j ≤ k) (hn : n ≤ j),
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z k n (hn.trans hj)
          ∂M.P.toMeasure ≤
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z k j hj ∂M.P.toMeasure := by
  obtain ⟨γ0, h0, H⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot μ hμ q hq hq1 z k j n hj hn ↦ lintegral_mono_ae ?_⟩
  filter_upwards [H γ hγ hle M hM hrot μ hμ] with ω ⟨hA, h⟩
  have e (l : ℤ) (hl : l ≤ k) : cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z k l hl =
      cellDensityAvg (energyMeasureOf none (μ ω) hA) q hq z k l hl :=
    (Cells.cellDensityAvg_energyMeasureOf none hA q hq z k l hl).symm
  rw [e, e]
  exact cellDensityAvg_le_of_le (h none).2.1 hq hq1 z hj hn

/-- The densities at `ν = 0` and at `ν > 0`: `(τ(Q)/|Q|)^q ≤ (tr 𝕐^ν_Q)^q + d^q |𝕐^ν_Q - τ(Q)/|Q||^q` for `q ≤ 1`. -/
private theorem density_rpow_le (M : ABKModel d) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (n : ℤ) (y : Fin d → ℤ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (ENNReal.ofReal (Matrix.trace (μ ω (cube (latticePt n y) n))) / volume (cube (latticePt n y) n)) ^ q ≤
      ENNReal.ofReal (Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt n y) n) ω) ^ q) +
        (d : ℝ≥0∞) ^ q * ENNReal.ofReal (zcomp_errY M 0 μ (n, y) ν ω ^ q) := by
  set Q := cube (latticePt n y) n
  set Y := energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 Q ω
  have hv : 0 < (volume Q).toReal := ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  have hY : 0 ≤ Matrix.trace Y := Local.trace_windowEnergyTensor_nonneg { M with nu := ν.1, nu_pos := ν.2 } 0 0 Q ω
  have hE := zcomp_errY_nonneg M 0 μ (n, y) ν ω
  have h1 : (volume Q).toReal⁻¹ * Matrix.trace (μ ω Q) ≤ Matrix.trace Y + d * zcomp_errY M 0 μ (n, y) ν ω := by
    have h2 : Matrix.trace (Y - (volume Q).toReal⁻¹ • μ ω Q) = Matrix.trace Y - (volume Q).toReal⁻¹ * Matrix.trace (μ ω Q) := by
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have h3 : |Matrix.trace (Y - (volume Q).toReal⁻¹ • μ ω Q)| ≤ d * zcomp_errY M 0 μ (n, y) ν ω := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ ↦
        abs_entry_le_matrixOperatorNorm (Y - (volume Q).toReal⁻¹ • μ ω Q) a a).trans_eq ?_)
      simp [zcomp_errY, Q, Y]
    rw [h2] at h3
    linarith [neg_abs_le (Matrix.trace Y - (volume Q).toReal⁻¹ * Matrix.trace (μ ω Q))]
  have h4 : ENNReal.ofReal (Matrix.trace (μ ω Q)) / volume Q ≤
      ENNReal.ofReal (Matrix.trace Y) + d * ENNReal.ofReal (zcomp_errY M 0 μ (n, y) ν ω) := by
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add hY (mul_nonneg (Nat.cast_nonneg _) hE)]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hv.le), ENNReal.ofReal_inv_of_pos hv,
      ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne, mul_comm, div_eq_mul_inv]
  refine (ENNReal.rpow_le_rpow h4 hq.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg hY hq.le, ENNReal.ofReal_rpow_of_nonneg hE hq.le]

/-- **The passage `ν → 0` at a fixed depth**: a bound for the mean of `⨍_P (tr 𝕐^ν_P)^q`, `q ≤ 1`, valid for all small
`ν > 0`, is a bound for the mean of `⨍_P (τ(P)/|P|)^q`. -/
theorem exists_lintegral_cellDensityAvg_trace_le_of_eventually (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (q : ℝ) (hq : 0 < q), q ≤ 1 → ∀ (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k), cube (latticePt k z) k ⊆ cube 0 0 →
      ∀ B : ℝ≥0∞, (∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ Matrix.trace (energyTensor
          { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt k z + latticePt n y) n) ω) ^ q) ∂M.P.toMeasure ≤ B) →
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z k n h ∂M.P.toMeasure ≤ B := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, h0, H⟩ := zcomp_tendsto_errY d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot μ hμ q hq hq1 z k n h hD B hB ↦ ?_⟩
  let w (y : Fin d → ℤ) : Fin d → ℤ := (fun i ↦ (3 : ℤ) ^ (k - n).toNat * z i) + y
  let S := (finite_cellIndex d n k).toFinset
  have hw (y : Fin d → ℤ) : latticePt k z + latticePt n y = latticePt n (w y) := Cells.latticePt_add_latticePt h z y
  have hQ (y) (hy : y ∈ S) : cube (latticePt n (w y)) n ⊆ cube 0 0 := by
    rw [← hw]
    exact (Cells.subset_of_mem_cubeCells (h := h) (Cells.mem_cubeCells.2
      ⟨y, (Set.Finite.mem_toFinset _).1 hy, rfl⟩)).trans hD
  have hdq : (d : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top d)
  let e (ν : {v : ℝ // 0 < v}) : ℝ≥0∞ := ∑ y ∈ S, (d : ℝ≥0∞) ^ q *
    ∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ (n, w y) ν ω ^ q) ∂M.P.toMeasure
  have he : Tendsto e (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have := tendsto_finsetSum (f := fun y ν ↦ (d : ℝ≥0∞) ^ q *
      ∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ (n, w y) ν ω ^ q) ∂M.P.toMeasure) S fun y hy ↦
      ENNReal.Tendsto.const_mul (H γ hγ hle M hM hrot 0 μ hμ n (w y) (hQ y hy) q hq) (Or.inr hdq)
    simpa using this
  rw [← one_mul B]
  refine Pressure.Energy.le_const_mul_of_tendsto_zero he ENNReal.one_ne_top (hB.mono fun ν hν ↦ ?_)
  rw [one_mul]
  have hm (y) (hy : y ∈ S) : Measurable fun ω ↦ (d : ℝ≥0∞) ^ q * ENNReal.ofReal (zcomp_errY M 0 μ (n, w y) ν ω ^ q) :=
    ((zcomp_measurable_errY M 0 μ hμ.2.1 (n, w y) (hQ y hy) ν).pow_const q).ennreal_ofReal.const_mul _
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ Matrix.trace (energyTensor
          { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt k z + latticePt n y) n) ω) ^ q) +
        ∑ y ∈ S, (d : ℝ≥0∞) ^ q * ENNReal.ofReal (zcomp_errY M 0 μ (n, w y) ν ω ^ q)) ∂M.P.toMeasure := by
      refine lintegral_mono fun ω ↦ ?_
      have hc : (1 : ℝ≥0∞) ≤ (cubeCells z k n h).card := by exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos
      rw [ofReal_cellAvg_eq_sum_div z h (g := fun y ↦ Matrix.trace (energyTensor
          { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt k z + latticePt n y) n) ω) ^ q) fun y ↦
        Real.rpow_nonneg (Local.trace_windowEnergyTensor_nonneg { M with nu := ν.1, nu_pos := ν.2 } 0 0 _ ω) q,
        cellDensityAvg, Cells.sum_cubeCells]
      simp only [hw]
      refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun y _ ↦
        density_rpow_le M μ n (w y) ν ω hq hq1) _).trans ?_
      rw [Finset.sum_add_distrib, ENNReal.add_div]
      gcongr
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le hc)
    _ = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ Matrix.trace (energyTensor
          { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt k z + latticePt n y) n) ω) ^ q) ∂M.P.toMeasure + e ν := by
      rw [lintegral_add_right _ (Finset.measurable_fun_sum _ hm), lintegral_finsetSum' _ fun y hy ↦ (hm y hy).aemeasurable]
      congr 1
      exact Finset.sum_congr rfl fun y _ ↦ lintegral_const_mul' _ _ hdq
    _ ≤ _ := add_le_add_left hν _

end ScalarMultifractal.Dimension.Upper
