module

public import AnomalousScaling.Frozen.Defs.molecularRatio
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# Joining, Step 2: the limit `ν ↓ 0` (08:226)

Two small facts for the passage to the limit: `ϱ_m → 0` as `ν ↓ 0` for a fixed scale `m`
(`exjmain_eventually_molecular`), and an inequality `X_ν ≤ A ∑_a (K S_ν G_ν(a) + c)` between convergent sequences in `[0,∞]`
survives in the limit, if the limits of `S_ν` and `G_ν(a)` are finite (`exjmain_limit`).
-/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- The molecular ratio at a fixed scale tends to `0` as `ν ↓ 0`. -/
theorem exjmain_eventually_molecular (γ cstar : ℝ) (m : ℤ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      AnomalousScaling.molecularRatio ν.1 γ cstar m ≤ r := by
  have hT : Tendsto (fun x : ℝ ↦ AnomalousScaling.molecularRatio x γ cstar m) (𝓝 0) (𝓝 0) := by
    have : Continuous fun x : ℝ ↦ AnomalousScaling.molecularRatio x γ cstar m := by
      unfold AnomalousScaling.molecularRatio
      fun_prop
    simpa [AnomalousScaling.molecularRatio] using this.tendsto 0
  have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  exact (hT.comp hv).eventually (eventually_le_nhds hr)

/-- Passing to the limit in `X ≤ A ∑_a (K S G_a + c)`. -/
theorem exjmain_limit {ι ι' : Type*} [Fintype ι'] {F : Filter ι} [F.NeBot] {X S : ι → ℝ≥0∞}
    {G : ι' → ι → ℝ≥0∞} {X0 S0 : ℝ≥0∞} {G0 : ι' → ℝ≥0∞} {A K c : ℝ≥0∞} (hA : A ≠ ⊤) (hK : K ≠ ⊤)
    (hX : Tendsto X F (𝓝 X0)) (hS : Tendsto S F (𝓝 S0)) (hG : ∀ a, Tendsto (G a) F (𝓝 (G0 a)))
    (hS0 : S0 ≠ ⊤) (hG0 : ∀ a, G0 a ≠ ⊤) (h : ∀ᶠ ν in F, X ν ≤ A * ∑ a, (K * S ν * G a ν + c)) :
    X0 ≤ A * ∑ a, (K * S0 * G0 a + c) := by
  refine le_of_tendsto_of_tendsto hX ?_ h
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun a _ ↦ ?_) (Or.inr hA)
  refine Tendsto.add ?_ tendsto_const_nhds
  exact ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hS (Or.inr hK)) (Or.inr (hG0 a)) (hG a)
    (Or.inr (ENNReal.mul_ne_top hK hS0))

end IntermittentField
