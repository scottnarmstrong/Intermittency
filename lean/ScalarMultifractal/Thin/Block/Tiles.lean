module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Pullback.Measurable
public import MatrixChaos.Frozen.Defs.brownianSL
public import ScalarMultifractal.Thin.Block.Form
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Ext.Setting.CellAverage
import IntermittentField.Ext.Setting.NestedEnergy
import IntermittentField.Genealogy.Translated.Polar
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.BrownianTree.Transport

/-! # The tiles of a block (Lemma 9.6, (i) and (ii))

Source: `sections/09-thin.tex:78`. The tiles are the cells of scale `s + b + 3` of `I = x + □_r`. For
a slope family `S` the average over the tiles of a cutoff of `S·𝕐_C S` to a band is close to its mean
for the matrix Brownian motion, and for most cells `Q` the energy tensor is close to that of the tile
which contains `Q`. The bounds are uniform in the law, the viscosity and the block, so the source's
argument by contradiction is not needed. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The indices of the cells of scale `n` of a cube of scale `k`. -/
@[expose] noncomputable def cellFin (d : ℕ) (n k : ℤ) : Finset (Fin d → ℤ) :=
  (finite_cellIndex d n k).toFinset

theorem mem_cellFin {n k : ℤ} {y : Fin d → ℤ} : y ∈ cellFin d n k ↔ y ∈ cellIndex d n k :=
  Set.Finite.mem_toFinset _

theorem card_cellFin (d : ℕ) {n k : ℤ} (h : n ≤ k) : (cellFin d n k).card = 3 ^ (d * (k - n).toNat) := by
  rw [cellFin, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k), TwoLevel.ncard_cellIndex_eq_pow h]

theorem card_cellFin_pos (d : ℕ) {n k : ℤ} (h : n ≤ k) : 0 < (cellFin d n k).card := by
  rw [card_cellFin d h]; positivity

/-- The average over the cells of a cube is a sum over `cellFin`. -/
theorem cellAvg_eq_sum (n k : ℤ) (f : (Fin d → ℤ) → ℝ) :
    cellAvg (cellIndex d n k) (fun y ↦ f y) = (∑ y ∈ cellFin d n k, f y) / (cellFin d n k).card :=
  Corollaries.LLN.cellAvg_eq_sum (finite_cellIndex d n k) f

/-! ### The cutoff to a band -/

/-- The cutoff `g_{S,x}`: one if `S·Y S` is in the band of width `θ/2` around `xL` and `|Y| ≤ B`, zero
unless it is in the band of width `3θ/4` and `|Y| < 2B`. -/
@[expose] noncomputable def bandCut (x θ L B : ℝ) (S : ι → Vec d) (Y : Mat d) : ℝ :=
  max 0 (min 1 ((quadForm S Y - Real.exp ((x - 3 * θ / 4) * L)) /
      (Real.exp ((x - θ / 2) * L) - Real.exp ((x - 3 * θ / 4) * L)))) *
    (max 0 (min 1 ((Real.exp ((x + 3 * θ / 4) * L) - quadForm S Y) /
      (Real.exp ((x + 3 * θ / 4) * L) - Real.exp ((x + θ / 2) * L)))) *
    max 0 (min 1 (2 - MatrixChaos.frobNorm Y / B)))

theorem bandCut_nonneg (x θ L B : ℝ) (S : ι → Vec d) (Y : Mat d) : 0 ≤ bandCut x θ L B S Y :=
  mul_nonneg (le_max_left _ _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))

theorem bandCut_le_one (x θ L B : ℝ) (S : ι → Vec d) (Y : Mat d) : bandCut x θ L B S Y ≤ 1 := by
  have h (z : ℝ) : max 0 (min 1 z) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h' {a b : ℝ} (hb : 0 ≤ b) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) : a * b ≤ 1 :=
    (mul_le_of_le_one_left hb ha₁).trans hb₁
  exact h' (mul_nonneg (le_max_left _ _) (le_max_left _ _)) (h _) (h' (le_max_left _ _) (h _) (h _))

theorem bandCut_eq_one {x θ L B : ℝ} (hθL : 0 < θ * L) (hB : 0 < B) {S : ι → Vec d} {Y : Mat d}
    (h₁ : Real.exp ((x - θ / 2) * L) ≤ quadForm S Y) (h₂ : quadForm S Y ≤ Real.exp ((x + θ / 2) * L))
    (h₃ : MatrixChaos.frobNorm Y ≤ B) : bandCut x θ L B S Y = 1 := by
  have e {z : ℝ} (hz : 1 ≤ z) : max 0 (min 1 z) = 1 := by rw [min_eq_left hz, max_eq_right zero_le_one]
  have e₁ : Real.exp ((x - 3 * θ / 4) * L) < Real.exp ((x - θ / 2) * L) :=
    Real.exp_lt_exp.2 (by linarith only [hθL])
  have e₂ : Real.exp ((x + θ / 2) * L) < Real.exp ((x + 3 * θ / 4) * L) :=
    Real.exp_lt_exp.2 (by linarith only [hθL])
  rw [bandCut, e, e, e, one_mul, one_mul]
  · have := (div_le_one hB).2 h₃
    linarith only [this]
  · rw [one_le_div (sub_pos.2 e₂)]
    linarith only [h₂]
  · rw [one_le_div (sub_pos.2 e₁)]
    linarith only [h₁]

theorem of_bandCut_ne_zero {x θ L B : ℝ} (hθL : 0 < θ * L) (hB : 0 < B) {S : ι → Vec d} {Y : Mat d}
    (h : bandCut x θ L B S Y ≠ 0) :
    Real.exp ((x - 3 * θ / 4) * L) < quadForm S Y ∧ quadForm S Y < Real.exp ((x + 3 * θ / 4) * L) ∧
      MatrixChaos.frobNorm Y < 2 * B := by
  have e {z : ℝ} (hz : max 0 (min 1 z) ≠ 0) : 0 < z := by
    by_contra hc
    exact hz (max_eq_left ((min_le_right _ _).trans (not_lt.1 hc)))
  have e₁ : Real.exp ((x - 3 * θ / 4) * L) < Real.exp ((x - θ / 2) * L) :=
    Real.exp_lt_exp.2 (by linarith only [hθL])
  have e₂ : Real.exp ((x + θ / 2) * L) < Real.exp ((x + 3 * θ / 4) * L) :=
    Real.exp_lt_exp.2 (by linarith only [hθL])
  have h₁ := e (left_ne_zero_of_mul h)
  have h₂ := e (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h₃ := e (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  rw [div_pos_iff_of_pos_right (sub_pos.2 e₁)] at h₁
  rw [div_pos_iff_of_pos_right (sub_pos.2 e₂)] at h₂
  refine ⟨sub_pos.1 h₁, sub_pos.1 h₂, ?_⟩
  rwa [sub_pos, div_lt_iff₀ hB] at h₃

theorem continuous_bandCut (x θ L B : ℝ) (S : ι → Vec d) :
    Continuous fun Y : Mat d ↦ bandCut x θ L B S Y := by
  have hf : Continuous fun Y : Mat d ↦ MatrixChaos.frobNorm Y := by
    simpa only [Real.rpow_one] using MatrixChaos.continuous_frobNorm_rpow (d := d) zero_le_one
  have hq := continuous_quadForm S
  unfold bandCut
  fun_prop

/-! ### Two forms of the Markov inequality -/

/-- An event of the shells of the scales at most `m` is measurable for the completed law. -/
theorem nullMeasurableSet_of_sigmaLE (M : ABKModel d) {m : ℤ} {U : Set (Vec d)}
    {A : Set (ℤ → ShellField d)} (hA : MeasurableSet[sigmaLE M m U] A) :
    NullMeasurableSet A M.P.toMeasure :=
  Root.sigmaLE_le_completedSigma M m U A hA

/-- If each of finitely many events has probability at most `ε`, then more than a fraction `β` of
them occur with probability at most `ε/β`. -/
theorem measure_card_filter_gt_le {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset α)
    {A : α → Set Ω} [∀ ω, DecidablePred fun y ↦ ω ∈ A y] (hA : ∀ y ∈ s, NullMeasurableSet (A y) P)
    {ε β : ℝ} (hβ : 0 < β) (h : ∀ y ∈ s, P (A y) ≤ ENNReal.ofReal ε) :
    P {ω | β * s.card < ((s.filter fun y ↦ ω ∈ A y).card : ℝ)} ≤ ENNReal.ofReal (ε / β) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  let f (ω : Ω) : ℝ≥0∞ := ∑ y ∈ s, (A y).indicator 1 ω
  have hf : ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (s.card * ε) := by
    change ∫⁻ ω, ∑ y ∈ s, (A y).indicator (fun _ ↦ 1) ω ∂P ≤ _
    rw [lintegral_finsetSum' _ fun y hy ↦ (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hA y hy)]
    calc ∑ y ∈ s, ∫⁻ ω, (A y).indicator 1 ω ∂P ≤ ∑ _y ∈ s, ENNReal.ofReal ε :=
          Finset.sum_le_sum fun y hy ↦ by rw [lintegral_indicator_one₀ (hA y hy)]; exact h y hy
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast]
  have hfm : AEMeasurable f P := Finset.aemeasurable_fun_sum _ fun y hy ↦
    aemeasurable_const.indicator₀ (hA y hy)
  have hfc (ω : Ω) : f ω = ENNReal.ofReal ((s.filter fun y ↦ ω ∈ A y).card : ℝ) := by
    rw [ENNReal.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [Set.indicator_apply]
  have h0 : 0 < β * s.card := by positivity
  refine (measure_mono fun ω (hω : _ < _) ↦ ?_).trans ((meas_ge_le_lintegral_div hfm
    (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top).trans ?_)
  · rw [Set.mem_ofPred_eq, hfc]
    exact ENNReal.ofReal_le_ofReal hω.le
  · refine (ENNReal.div_le_div_right hf _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos h0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

/-- Transport of an event of the block `□_r` to the block `x + □_r`. -/
theorem measure_envPull_preimage (M : ABKModel d) (hR : IsRotationInvariant M) (x : Vec d)
    {A : Set (ℤ → ShellField d)} (hA : MeasurableSet A) :
    M.P.toMeasure {ω | envPull 1 x ω ∈ A} = M.P.toMeasure A := by
  conv_rhs => rw [← map_envPull M hR (one_mem _) x]
  exact (Measure.map_apply (measurable_envPull 1 x) hA).symm

end ScalarMultifractal.Thin.Block
