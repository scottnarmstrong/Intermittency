module

public import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Semigroup.Regularity
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # `𝒫_u f` is a bounded continuous function

For `f ∈ C^4` with `‖f‖* < ∞` the function `𝒫_u f` is `C^4` with finite weighted norm
(`pgsemi_contDiff_norm_le`), hence bounded and continuous. -/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d N r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Mat d}

/-- `𝒫_u f` as a bounded continuous function. -/
theorem pglaw_semi_bcf (hd : 2 ≤ d) (hN : N ≤ 2) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (u : ℝ≥0) {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hn : pgsemiNorm f ≠ ∞) :
    ∃ g : (Fin N → Fin r → Mat d) →ᵇ ℝ, ∀ V, g V = pgsemiP hG u f V := by
  obtain ⟨C, -, H⟩ := pgsemi_contDiff_norm_le d hd u
  obtain ⟨hg, hgn⟩ := H hN hG u le_rfl hf hn
  have hn' : pgsemiNorm (pgsemiP hG u f) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) hgn
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hg.continuous (pgsemiNorm (pgsemiP hG u f)).toReal
    fun V ↦ by simpa using pgsemi_abs_le_norm hn' V, fun _ ↦ rfl⟩

end IntermittentField
