module

public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Dimension.Upper.LocalDim
import ScalarMultifractal.Dimension.Upper.Rate

/-! # The upper local dimension of a random measure from its fractional moments along blocks

Source: *The multifractal structure*, `sections/14-forced.tex:257`, the first half of "Dimensions"
in the proof of Proposition 13.6(c). The fractional moment is known at the depths `N_K = 2 + K T`
only. For null faces the average of `(μ(P)/|P|)^q`, `q < 1`, is nonincreasing in the depth, so its
mean decays at every depth, and the argument of Theorem 3.3(b) applies. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- **The upper local dimension on one tile.** Let `μ` be a random measure with null faces and
`E ⨍_{P ∈ C_{-N}(I₀)} (μ(P)/|P|)^q ≤ C 3^{-βN}` for `N = 2 + K T`, `K ≥ 10`, where `I₀` is a lattice
cube of scale `-2`. If `(d - s)(1 - q) < β`, almost surely the upper local dimension of `μ` is at
most `s` at almost every point of `I₀`. -/
theorem ae_upperLocalDim_le_of_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Ω → Measure (Vec d)}
    (hm : ∀ B, MeasurableSet B → AEMeasurable (fun ω ↦ μ ω B) P)
    (hfr : ∀ᵐ ω ∂P, ∀ (n : ℤ) (w : Fin d → ℤ), μ ω (frontier (cube (latticePt n w) n)) = 0) {q : ℝ}
    (hq : 0 < q)
    (hq1 : q < 1) (z : Fin d → ℤ) {T : ℕ} (hT : 0 < T) {C β s : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hs : (d - s) * (1 - q) < β)
    (h : ∀ K : ℕ, 10 ≤ K → ∫⁻ ω, cellDensityAvg (μ ω) q hq z (-2) (-(2 + (K * T : ℕ))) (by
      omega) ∂P ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(β * (2 + (K * T : ℕ)))))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂μ ω, x ∈ cube (latticePt (-2) z) (-2) → upperLocalDim (μ ω) x ≤ (s : EReal) := by
  have h3 : (0 : ℝ) < 3 := three_pos
  let A (k : ℕ) (ω : Ω) : ℝ≥0∞ := cellDensityAvg (μ ω) q hq z (-2) (-(2 + k)) (by omega)
  have hAm (k : ℕ) : AEMeasurable (A k) P := by
    refine AEMeasurable.div_const (Finset.aemeasurable_fun_sum _ fun Q hQ ↦ ?_) _
    obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hQ
    exact ((hm _ (cube_isDomain _ _).1.measurableSet).div_const _).pow_const q
  have hanti : Antitone fun k : ℕ ↦ ∫⁻ ω, A (10 * T + k) ω ∂P := fun k k' hk ↦
    lintegral_mono_ae <| by
    filter_upwards [hfr] with ω hω
    exact Dimension.Upper.cellDensityAvg_le_of_le hω hq hq1.le z (by omega) (by push_cast; omega)
  have hA (K : ℕ) : ∫⁻ ω, A (10 * T + K * T) ω ∂P ≤
    ENNReal.ofReal (C * Real.exp (-(β * T * Real.log 3 * K))) := by
    have h1 := h (10 + K) (Nat.le_add_right _ _)
    simp only [add_mul] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
    rw [Real.rpow_def_of_pos h3, Real.exp_le_exp]
    have h2 : 0 ≤ Real.log 3 * (β * (2 + 10 * T)) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
    push_cast
    linarith only [h2]
  -- the rate of the means at every depth
  set R : ℝ := β * T * Real.log 3
  have hR : 0 ≤ R := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
  have hrate := Dimension.Upper.le_rpow_of_blocks hanti hT (A := C) (B := C) hC hC hβ (le_refl R)
    (le_refl R)
    (by simpa using hA 0) fun K _ ↦
      (hA K).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
      have := Real.exp_pos (-(R * ((K : ℝ) - 2)))
      have := Real.exp_pos (-(R * K))
      linarith) hC))
  set C' : ℝ := (18 * C + C) * Real.exp (10 * R)
  have hu : 0 < (β - (d - s) * (1 - q)) / 2 := by linarith only [hs]
  filter_upwards [hfr, Dimension.Upper.ae_eventually_le_rpow_of_lintegral_le (fun k ↦
    hAm (10 * T + k))
    (C := C' * (3 : ℝ) ^ (β * (2 + 10 * T))) (s := -β) (n := 2 + 10 * T) fun k ↦
      (hrate k).trans_eq (by
      rw [mul_assoc C', ← Real.rpow_add h3]
      ring_nf)] with ω hω hev
  refine Dimension.Upper.ae_upperLocalDim_le_of_cellDensityAvg hω hq hq1 (β :=
    β - (β - (d - s) * (1 - q)) / 2) 2 z
    (by linarith only [hs]) ?_
  rw [← map_add_atTop_eq_nat (10 * T), eventually_map]
  filter_upwards [hev _ hu] with k hk
  rw [add_comm k]
  refine hk.trans_eq ?_
  push_cast
  ring_nf

end ScalarMultifractal.Forced
