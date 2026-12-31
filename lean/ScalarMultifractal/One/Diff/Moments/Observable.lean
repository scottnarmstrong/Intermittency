module

public import IntermittentField.Frozen.Defs.cellOf
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.Levels.Parent.Viscous
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Ext.Energy.Total
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Second.Frac.Energy
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Blocks.Moment
import ScalarMultifractal.One.Blocks.Scales
import ScalarMultifractal.One.Diff.Moments.Annulus
import ScalarMultifractal.One.Pair.TraceLimit

/-! # The observable and the moments of the trace (Section 14.2, Steps 0-1)

Source: `sections/14b-one.tex:241-244` (e.dif0.mom) and `:251-256` (e.dif0.Z). The fraction
`Z_T^{(r)}(I)` is defined for any property `bad m z` of the cells `3^m z + □_m`; in the source `bad` is
`p_Q ∉ 𝓕_S`. The constants `c_A` and `C₂` of the moment bounds depend only
on `d` and `c_*`. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

open Classical in
/-- `Z_T^{(r)}(I)` (e.dif0.Z), for the cell `I` of scale `-2 - r - TMH` which contains `x`: the fraction
of the super-blocks `t < T` such that `bad` holds for the cells of `x` of the scales
`-2 - (r + jH + B)`, for every `j ∈ [tM, (t+1)M)`. -/
@[expose] noncomputable def failedFraction (bad : ℤ → (Fin d → ℤ) → Prop) (H B M r T : ℕ) (x : Vec d) : ℝ :=
  ({t ∈ Finset.range T | ∀ j ∈ Finset.Ico (t * M) ((t + 1) * M),
    bad (-2 - (r + j * H + B : ℕ)) (cellOf (-2 - (r + j * H + B : ℕ)) x)}.card : ℝ) / T

/-- `Z_T^{(r)}(I)` does not depend on the point of `I`. -/
theorem failedFraction_eq_of_mem (bad : ℤ → (Fin d → ℤ) → Prop) {H B M r T : ℕ} (hB : B ≤ H)
    {z : Fin d → ℤ} {x y : Vec d}
    (hx : x ∈ cube (latticePt (-2 - (r + T * M * H : ℕ)) z) (-2 - (r + T * M * H : ℕ)))
    (hy : y ∈ cube (latticePt (-2 - (r + T * M * H : ℕ)) z) (-2 - (r + T * M * H : ℕ))) :
    failedFraction bad H B M r T x = failedFraction bad H B M r T y := by
  have hcell {m : ℤ} (hm : -2 - ((r + T * M * H : ℕ) : ℤ) ≤ m) : cellOf m x = cellOf m y := by
    have h := Blocks.cube_cellOf_subset hm y
    rw [cellOf_eq_of_mem hy] at h
    exact cellOf_eq_of_mem (h hx)
  classical
  unfold failedFraction
  congr 3
  refine Finset.filter_congr fun t ht ↦ forall₂_congr fun j hj ↦ ?_
  have h1 : j + 1 ≤ T * M := (Nat.succ_le_of_lt (Finset.mem_Ico.1 hj).2).trans
    (Nat.mul_le_mul_right M (Finset.mem_range.1 ht))
  have h2 := Nat.mul_le_mul_right H h1
  rw [add_mul, one_mul] at h2
  rw [hcell (by omega)]

/-- **(e.dif0.mom)** The mean trace of `A_*` is bounded below and the second moment of the trace of `D`
is bounded, uniformly in the viscosity and at zero viscosity. The bounds and the threshold depend only on
`d` and `c_*`. -/
theorem exists_trace_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (cA γ₀ : ℝ) (C₂ : ℝ≥0∞), 0 < cA ∧ 0 < γ₀ ∧ C₂ ≠ ∞ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ENNReal.ofReal cA ≤ ∫⁻ ω, viscousMeasure M ω none (cube 0 (-2)) ∂M.P.toMeasure ∧
      ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂M.P.toMeasure ≤ C₂ ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
      ENNReal.ofReal cA ≤ ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure ∧
      ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 0) ^ 2 ∂M.P.toMeasure ≤ C₂ := by
  obtain ⟨γ₁, c, _, hγ₁, hc, _, H₁⟩ := exenergy_total d hd cstar hcstar
  obtain ⟨C, γ₂, hC, hγ₂, H₂⟩ := Blocks.exists_lintegral_trace_energyTensor_sq_le d hd cstar hcstar
  obtain ⟨C₀, γ₃, hC₀, hγ₃, H₃⟩ := Blocks.exists_lintegral_trace_sq_le d hd cstar hcstar
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  have hVt : volume (cube (0 : Vec d) (-2)) ≠ ∞ :=
    ((measure_mono hAD).trans_lt (cube_isDomain 0 0).2.1.measure_lt_top).ne
  have hV : 0 < (volume (cube (0 : Vec d) (-2))).toReal := by
    rw [TwoLevel.chain_volume_cube]; positivity
  set V := (volume (cube (0 : Vec d) (-2))).toReal
  have hcA : ENNReal.ofReal (c * (d * V)) = ENNReal.ofReal c * ENNReal.ofReal (d * V) :=
    ENNReal.ofReal_mul hc.le
  refine ⟨c * (d * V), min γ₁ (min γ₂ γ₃), max C C₀, by positivity, lt_min hγ₁ (lt_min hγ₂ hγ₃),
    (max_lt hC.lt_top hC₀.lt_top).ne, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  refine ⟨?_, ?_, fun μ hE hμ ↦ ⟨?_, ?_⟩⟩
  · have h := (H₁ γ hγ hle.1 M hM hrot).1 ⟨M.nu, M.nu_pos⟩
    rw [hcA]
    refine (mul_le_mul_left h _).trans_eq ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [Pair.viscousMeasure_none_eq_trace M ω (measurableSet_cube 0 (-2)) hAD,
      ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_toReal hVt,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine congrArg ENNReal.ofReal ?_
    change _ = V * _
    field_simp
  · refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_))
      ((H₂ γ hγ hle.2.1 M hM hrot).trans (le_max_left _ _))
    rw [Pair.viscousMeasure_none_eq_trace M ω (measurableSet_cube 0 0) subset_rfl, sofrac_volume_cube,
      one_mul]
  · obtain ⟨he, hl, -⟩ := (H₁ γ hγ hle.1 M hM hrot).2 μ hE 2 le_rfl
    rw [he] at hl
    rw [hcA]
    refine (mul_le_mul_left hl _).trans_eq ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [traceMeasure_apply _ (measurableSet_cube 0 (-2)), ← ENNReal.ofReal_mul' (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  · refine le_trans (lintegral_mono fun ω ↦ ?_)
      ((H₃ γ hγ hle.2.2 M hM hrot μ hE).trans (le_max_right _ _))
    gcongr
    refine (measure_mono (Set.subset_univ _)).trans ?_
    rw [traceMeasure_apply _ .univ]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end ScalarMultifractal.One.Diff.Moments
