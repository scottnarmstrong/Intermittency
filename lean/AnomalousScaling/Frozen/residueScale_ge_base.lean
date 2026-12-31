module

import AnomalousScaling.Provider.residueScale_ge_base
public import AnomalousScaling.Frozen.Defs.residueScale

/-!
# Lemma 14.13

AZ, `sections/14-increments.tex:105-107`: Lemma 4.2 (`induction_residue`) with `𝒮_p` replaced, in
(i), (iii), the conditions `𝓗_K` and the conclusion, by any function `𝒟` from the integers `l ≥ L₀`
to `[0, ∞]`.

* `𝒟` is a function on `{l : ℤ // n + 2 ≤ l}` (the printed domain). Its scales `m_a` are
  `residueScale`; `residueScale_ge_base` and `residueScale_step` type them.
* The condition `𝓗^𝒟_K(b)` (`14-increments.tex:124`, Definition 3.3(b) with `𝒟` for `𝒮_p`)
  is written inline (`H`), with the four clauses of `AlmostMonotone` in the same order; there is no
  new carrier. For `𝒟 = 𝒮_p` it is `AlmostMonotone` by unfolding.
* Law-free form: the law enters Lemma 4.2 only through `ν = M.nu` and `γ = M.gamma`, so the
  statement quantifies over `ν > 0` and uses one block length `h = blockLength κ γ` for the residue
  and the clock. `induction_residue` is its instance `ν = M.nu`, `𝒟 = 𝒮_p`, after `M.gamma = γ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- The scales `m_a = L₀ + r + ah`, `a ≥ 0`, of a residue lie in `[L₀, ∞)`. -/
theorem residueScale_ge_base (n h : ℤ) (res : Fin h.toNat) (a : ℕ) :
    n + 2 ≤ residueScale n h res a :=
  by exact AnomalousScaling.Provider.residueScale_ge_base n h res a

end

end AnomalousScaling
