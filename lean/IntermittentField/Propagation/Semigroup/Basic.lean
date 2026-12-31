module

public import IntermittentField.Frozen.Defs.generator
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Brownian propagation on tuples

The semigroup, covariance generator, and weighted test-function norm of §7.
-/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d N r : ℕ}

/-- The independent-copy Brownian semigroup, acting by right multiplication (04:149). -/
@[expose] def pgsemiP {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (u : ℝ≥0) (f : (Fin N → Fin r → Mat d) → ℝ) (V : Fin N → Fin r → Mat d) : ℝ :=
  ∫ ω : Fin N → Ω₀, f (fun i j ↦ V i j * MatrixChaos.brownianSL hG₀ u (ω i))
    ∂Measure.pi (fun _ ↦ P₀)

/-- The generator (04:15), summed over the independent copies of the driving noise. -/
@[expose] def pgsemiL (f : (Fin N → Fin r → Mat d) → ℝ) (V : Fin N → Fin r → Mat d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a, ∑ b, ∑ c, ∑ e, MatrixChaos.chat d a b c e *
    fderiv ℝ (fderiv ℝ f) V
      (fun k j ↦ if k = i then V k j * Matrix.single a b 1 else 0)
      (fun k j ↦ if k = i then V k j * Matrix.single c e 1 else 0)

/-- Frobenius length of all the entries in a tuple of matrix tuples. -/
@[expose] def pgsemiFrob (V : Fin N → Fin r → Mat d) : ℝ :=
  Real.sqrt (∑ i, ∑ j, MatrixChaos.frobNorm (V i j) ^ 2)

/-- The weighted derivative norm (04:19), evaluated on Frobenius unit balls. -/
@[expose] def pgsemiNorm (f : (Fin N → Fin r → Mat d) → ℝ) : ℝ≥0∞ :=
  ⨆ l : Fin 5, ⨆ V, ⨆ h : {h : Fin (l : ℕ) → Fin N → Fin r → Mat d //
      ∀ i, pgsemiFrob (h i) ≤ 1},
    ENNReal.ofReal ((1 + pgsemiFrob V) ^ (l : ℕ) * |iteratedFDeriv ℝ (l : ℕ) f V h|)

end

end IntermittentField
