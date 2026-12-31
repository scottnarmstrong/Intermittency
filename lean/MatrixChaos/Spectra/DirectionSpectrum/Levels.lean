module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Spectra.TraceSpectrum.Rates
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Variational.Saturation
import MatrixChaos.Spectra.ExactDimension.Restriction

/-! # The direction spectrum from rate bounds and levels (`12-spectra.tex:194–201`)

For one measure, lower bounds on the partition rates at the subcritical orders and lower bounds
on the dimensions of the levels `A_e(t) = d + v/2 - v t` give the limits of the partition
exponents and the upper bound `F_e(t) = d - (v/2) t²` for the packing dimension of these levels.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {v : ℝ} {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
  {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]

/-- The exponent at a nonzero subcritical order whose level has the expected dimension
(`12-spectra.tex:199`). -/
theorem tendsto_partitionExponent_direction (hd : 2 ≤ d) {q : ℝ} (hq : q ≠ 0)
    (hT : ((d * (q - 1) - energyK v q : ℝ) : EReal) ≤
      lowerPartitionRate μ q (cubeCells a r hr) hq 1 (by decide)
        (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N))
    (hlev : ((d - v / 2 * q ^ 2 : ℝ) : EReal) ≤ hausdorffDim
      (exactLevelSet μ (d + v / 2 - v * q) (openCube a r hr) (openCube_isOpen a r hr))) :
    Tendsto (fun N => partitionExponent μ q (cubeCells a r hr (N + 1)) (N + 1)
      (Nat.succ_pos N) hq (cubeCells_nonempty a r hr (N + 1))
      (cubeCells_measurableSet a r hr (N + 1))) atTop
      (𝓝 ((d * (q - 1) - v / 2 * q * (q - 1) : ℝ) : EReal)) := by
  refine tendsto_partitionExponent_of_rates hq hT
    ((upperPartitionRate_le_of_level hd hq hlev).trans_eq ?_)
  congr 1
  ring

/-- The exponents beyond a saturation order `s`, by the power comparison (`12-spectra.tex:199`). -/
theorem tendsto_partitionExponent_direction_saturated (hd : 2 ≤ d) {s q : ℝ} (hs : s ≠ 0)
    (hsd : v / 2 * s ^ 2 = d) (hsq : 1 ≤ q / s) (hq : q ≠ 0)
    (hT : ((d * (s - 1) - energyK v s : ℝ) : EReal) ≤
      lowerPartitionRate μ s (cubeCells a r hr) hs 1 (by decide)
        (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N))
    (hlev : ((d - v / 2 * s ^ 2 : ℝ) : EReal) ≤ hausdorffDim
      (exactLevelSet μ (d + v / 2 - v * s) (openCube a r hr) (openCube_isOpen a r hr))) :
    Tendsto (fun N => partitionExponent μ q (cubeCells a r hr (N + 1)) (N + 1)
      (Nat.succ_pos N) hq (cubeCells_nonempty a r hr (N + 1))
      (cubeCells_measurableSet a r hr (N + 1))) atTop
      (𝓝 ((q * (d + v / 2 - v * s) : ℝ) : EReal)) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = s * p := ⟨q / s, (mul_div_cancel₀ q hs).symm⟩
  rw [mul_div_cancel_left₀ p hs] at hsq
  have hτ : d * (s - 1) - energyK v s = s * (d + v / 2 - v * s) := by
    unfold energyK
    linear_combination hsd
  refine tendsto_partitionExponent_of_rates hq ?_
    ((upperPartitionRate_le_of_level hd hq hlev).trans_eq ?_)
  · refine le_of_eq_of_le ?_ (le_lowerPartitionRate_mul_order μ _ _ _ _ hs hsq hT)
    rw [hτ]
    congr 1
    ring
  · rw [hsd, sub_self, sub_zero]

/-- The packing bound at every level, including `t = 0`, from the orders near `t`
(`12-spectra.tex:201`). -/
theorem packingDim_directionLevel_le (hd : 2 ≤ d) {t : ℝ}
    (hT : ∀ᶠ q in 𝓝 t, ∀ hq : q ≠ 0, ((d * (q - 1) - energyK v q : ℝ) : EReal) ≤
      lowerPartitionRate μ q (cubeCells a r hr) hq 1 (by decide)
        (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N)) :
    packingDim (exactLevelSet μ (d + v / 2 - v * t) (openCube a r hr) (openCube_isOpen a r hr)) ≤
      ((d - v / 2 * t ^ 2 : ℝ) : EReal) := by
  have : (𝓝[{0}ᶜ] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_compl_singleton 0 t)
  have hc : Continuous fun q : ℝ =>
      ((d - v / 2 * t ^ 2 + v / 2 * (t - q) ^ 2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (by fun_prop)
  have hlim := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [nhdsWithin_le_nhds hT, self_mem_nhdsWithin] with q hTq hq
  refine (partitionRate_exactLevelSet hd a hr μ _ hq).1.trans
    ((EReal.sub_le_sub le_rfl (hTq hq)).trans_eq ?_)
  rw [← EReal.coe_sub]
  congr 1
  unfold energyK
  ring

/-- A level strictly on the outer side of a saturation order `s` is empty (`12-spectra.tex:201`). -/
theorem directionLevel_eq_empty (hd : 2 ≤ d) {s α : ℝ} (hs : s ≠ 0) (hsd : v / 2 * s ^ 2 = d)
    (hα : s * (α - (d + v / 2 - v * s)) < 0)
    (hT : ((d * (s - 1) - energyK v s : ℝ) : EReal) ≤
      lowerPartitionRate μ s (cubeCells a r hr) hs 1 (by decide)
        (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N)) :
    exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr) = ∅ := by
  refine (partitionRate_exactLevelSet hd a hr μ α hs).2.1
    ((EReal.sub_le_sub le_rfl hT).trans_lt ?_)
  rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  unfold energyK
  linear_combination hα - hsd

end MatrixChaos.Spectra
