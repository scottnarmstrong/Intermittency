module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.BrownianMotion.Basic
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Lengths.LogBM.Restart

/-! Proof of `MatrixChaos.exists_isBrownianReal_energyDensity`.

The left Euler-product restart gives independent log-length increments. Standardizing the
fixed-time Gaussian laws gives a pre-Brownian motion, which transfers to the continuous version.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(i), second sentence: for `x ∈ ℝ^d` and `e ∈ S^{d-1}` there is a standard Brownian
motion `B` with `e · 𝓟_t(x) e = exp(2 β b(𝖢)^{1/2} B_t - 2 b(𝖢) β² t)` for all `t ≥ 0`, almost
surely; for every continuous version `Y` of `(E_t(x))_t`. -/
theorem exists_isBrownianReal_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin d)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y fun t => sepChaos hX β t x) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        e ⬝ᵥ ((Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) *ᵥ e) =
          Real.exp (2 * β * Real.sqrt (tensorB d σS2) * B t ω -
            2 * tensorB d σS2 * β ^ 2 * t) :=
  by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hG, hsep⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
  have hY' : IsContinuousVersion P Y (leftBrownian hG β) :=
    ⟨hY.1, hY.2.1, fun t => hsep t ▸ hY.2.2 t⟩
  have hpos := logBM_ae_length_pos hd hS.le hΩ hne hG he hY'
  let a := tensorA d σS2 σΩ2
  let b := tensorB d σS2
  let c := β * Real.sqrt b
  let B (t : ℝ≥0) (ω : Ω) :=
    (Real.log (euclidNorm (Y t ω *ᵥ e)) - β ^ 2 * a * t) / c
  have hb : 0 < b := by dsimp [b, tensorB]; positivity
  have hc : c ≠ 0 := mul_ne_zero hβ (Real.sqrt_ne_zero'.2 hb)
  refine ⟨B, logBM_isBrownianReal hd hS.le hΩ hne hG hc he hY', hpos.mono ?_⟩
  intro ω hω t
  have hsq : euclidNorm (Y t ω *ᵥ e) ^ 2 = (Y t ω *ᵥ e) ⬝ᵥ (Y t ω *ᵥ e) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg ((Y t ω *ᵥ e) i))
  have hlog := Real.exp_log (hω t)
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    ← hsq, ← hlog, ← Real.exp_nat_mul, smul_eq_mul, ← Real.exp_add]
  congr 1
  have hB : c * B t ω = Real.log (euclidNorm (Y t ω *ᵥ e)) - β ^ 2 * a * t :=
    mul_div_cancel₀ _ hc
  have ha : tensorC σS2 σΩ2 = 2 * a + 2 * b := by dsimp [a, b, tensorA]; ring
  rw [ha]
  rw [show 2 * β * Real.sqrt (tensorB d σS2) * B t ω = 2 * (c * B t ω) by
    dsimp only [c, b]
    ring, hB]
  norm_num
  ring

end MatrixChaos.Provider
