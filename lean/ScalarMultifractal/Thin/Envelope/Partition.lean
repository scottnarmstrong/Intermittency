module

public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Pressure.Almost.PowerAverage
import Mathlib.MeasureTheory.Integral.MeanInequalities
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Thin.Envelope.Rates

/-! # Partition sums and the averages `E_N(q)` (Section 9.4)

Source: `sections/09-thin.tex:170-172`. The rates of `∑_Q μ(Q)^q` and of `E_N(q)` differ by
`d(1 - q)`; Hölder's inequality in the order, for one realization and for the means; `μ_ξ ≤ τ` on the
cells. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Thin.Envelope

open Pressure.Almost (powerAvg)

variable {d : ℕ}

/-- The partition sum of depth `N + 2` in terms of `E_{N+2}(q)`. -/
theorem partitionSum_eq (m : Set (Vec d) → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (N : ℕ) :
    ∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega), m Q ^ q =
      ENNReal.ofReal ((3 : ℝ) ^ (d * (1 - q) * ((N : ℝ) + 2) - 2 * d)) *
        cellDensityAvg m q hq 0 (-2) (-((N : ℤ) + 2)) (by omega) := by
  rw [Cells.cellDensityAvg_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num)]
  push_cast
  rw [show (d : ℝ) * (1 - q) * ((N : ℝ) + 2) - 2 * d + d * (-((N : ℝ) + 2) * (1 - q) - -2) = 0 by ring,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- An upper rate of `E_N(q)` gives an upper rate of the partition sums. Here `X` is any sequence
proportional to `Y` with the factor of `partitionSum_eq`: one realization, or the means. -/
theorem upperLogRate_partition_le {X Y : ℕ → ℝ≥0∞} {q s : ℝ}
    (h : ∀ N : ℕ, X N = ENNReal.ofReal ((3 : ℝ) ^ (d * (1 - q) * ((N : ℝ) + 2) - 2 * d)) * Y N)
    (hY : upperLogRate Y ≤ s) : upperLogRate X ≤ ((d * (1 - q) + s : ℝ) : EReal) := by
  refine upperLogRate_le_add (f := fun N ↦ (3 : ℝ) ^ (d * (1 - q) * ((N : ℝ) + 2) - 2 * d))
    (fun u hu ↦ .of_forall fun k ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (.of_forall fun N ↦ (h N).le) hY
  have : 0 ≤ u * ((k : ℝ) + 2) := by positivity
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- A lower rate of the partition sums gives a lower rate of `E_N(q)`. -/
theorem le_lowerLogRate_average {X Y : ℕ → ℝ≥0∞} {q s : ℝ}
    (h : ∀ N : ℕ, X N = ENNReal.ofReal ((3 : ℝ) ^ (d * (1 - q) * ((N : ℝ) + 2) - 2 * d)) * Y N)
    (hX : (s : EReal) ≤ lowerLogRate X) : ((d * (q - 1) + s : ℝ) : EReal) ≤ lowerLogRate Y := by
  refine le_lowerLogRate_add (f := fun N ↦ (3 : ℝ) ^ (-(d * (1 - q) * ((N : ℝ) + 2) - 2 * d)))
    (fun u hu ↦ .of_forall fun k ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (.of_forall fun N ↦ ?_) hX
  · have : 0 ≤ u * ((k : ℝ) + 2) := by positivity
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Hölder's inequality in the order, including the order zero. -/
theorem powerAvg_holder {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {p r θ : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    powerAvg s f (θ * p + (1 - θ) * r) ≤ powerAvg s f p ^ θ * powerAvg s f r ^ (1 - θ) := by
  refine le_of_eq_of_le ?_ (Dimension.Upper.average_rpow_mul_rpow_le s (fun i ↦ f i ^ p)
    (fun i ↦ f i ^ r) h0 (sub_nonneg.2 h1) (by ring))
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm p, mul_comm r,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg (sub_nonneg.2 h1) hr)]

/-- Hölder's inequality in the order for the means. -/
theorem lintegral_powerAvg_holder {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) {p r θ : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∫⁻ ω, powerAvg s (f · ω) (θ * p + (1 - θ) * r) ∂P ≤
      (∫⁻ ω, powerAvg s (f · ω) p ∂P) ^ θ * (∫⁻ ω, powerAvg s (f · ω) r ∂P) ^ (1 - θ) := by
  have hm (t : ℝ) : AEMeasurable (fun ω ↦ powerAvg s (f · ω) t) P :=
    ((Finset.measurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).div_const _).aemeasurable
  exact (lintegral_mono fun ω ↦ powerAvg_holder s (f · ω) hp hr h0 h1).trans
    (ENNReal.lintegral_mul_norm_pow_le (hm p) (hm r) h0 (sub_nonneg.2 h1) (by ring))

/-- The average of the order zero is one. -/
theorem powerAvg_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ≥0∞) :
    powerAvg s f 0 = 1 := by
  simp only [powerAvg, ENNReal.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (by exact_mod_cast hs.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- On Borel sets `μ_ξ ≤ τ`. -/
theorem energyCellMass_le_none (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)}
    (hE : MeasurableSet E) : energyCellMass s A E ≤ energyCellMass none A E := by
  rw [← energyMeasureOf_apply s hA hE, ← energyMeasureOf_apply none hA hE]
  cases s with
  | none => exact le_rfl
  | some ξ => exact Dimension.Measures.slopeEnergyMeasure_le_traceMeasure hA ξ.2 E

/-- `E_N(q)` of `μ_ξ` is at most that of `τ`. -/
theorem cellDensityAvg_le_none (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {q : ℝ}
    (hq : 0 < q) (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    cellDensityAvg (energyCellMass s A) q hq z k n h ≤
      cellDensityAvg (energyCellMass none A) q hq z k n h :=
  Pressure.Almost.powerAvg_mono (fun Q hQ ↦ ENNReal.div_le_div_right
    (energyCellMass_le_none s hA (cubeCells_measurableSet z k n h Q hQ)) _) hq.le

end ScalarMultifractal.Thin.Envelope
