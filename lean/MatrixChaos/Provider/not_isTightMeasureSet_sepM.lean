module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepM
public import Mathlib.MeasureTheory.Measure.Tight

import MatrixChaos.Frozen.exists_isEnergyLimit
import MatrixChaos.Frozen.noiseConst_pos
import MatrixChaos.Noise.CLT.CharFun
import MatrixChaos.Noise.Stable.Measurable
import MatrixChaos.Noise.Stable.Nondegenerate
import MatrixChaos.Noise.Stable.Tight

/-! # Theorem 4.6(i), last sentence: no tightness (`not_isTightMeasureSet_sepM`)

`sections/10-pf-noise.tex:56–57` (Step 5). We use the characteristic functions of
`tendsto_condExp_charFun_sepM` for `ζ = 1`, `s = 0` and `u = Id`, where
`⟪u, ρ_t⁻¹ M_t(f)⟫ = ρ_t⁻¹ tr M_t(f)`. If `(M_t(f))_t` were tight, the left side would tend to one,
so `E[e^{-V/2}] = 1` with `V = (c/d) ∫ f² dν`, which forces `V = 0` almost surely; this contradicts
`E[𝓜_∞(A)] = |A| Id` (`Noise/Stable/Nondegenerate`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.6(i), last sentence: for `d ≤ γ < d(d + 2)/2`, `(M_t(f))_{t ≥ 0}` is not tight if
`f ∈ C_c(ℝ^d)` is nonnegative and not zero. -/
theorem not_isTightMeasureSet_sepM (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hγ' : β ^ 2 < d * (d + 2) / 2) (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (hf : f ≠ 0) :
    ¬ IsTightMeasureSet (Set.range fun t : ℝ≥0 => P.map (sepM E' t f)) := by
  intro htight
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at hγ
    linarith
  have hc := noiseConst_pos hd hk₀ hrad hγ
  obtain ⟨ν, dens, hν⟩ := exists_isEnergyLimit hd (by norm_num) (by norm_num) hk₀ hX hβ
  let u : EuclideanSpace ℝ (Fin 1 × Fin d × Fin d) :=
    WithLp.toLp 2 fun p => if p.2.1 = p.2.2 then 1 else 0
  have hlim := Noise.tendsto_condExp_charFun_sepM hX hd hk₀ hrad hγ hγ' hE' hν
    (m := 1) (f := fun _ => f) (fun _ => hfc) (fun _ => hfs) (ζ := fun _ => 1) (s := 0)
    stronglyMeasurable_const ⟨1, fun _ => by simp⟩ u
  have hone := Noise.stable_tendsto_integral_exp_one_of_tight (P := P) (Y := fun t => sepM E' t f)
    (fun t => Noise.stable_measurable_sepM hE' t hfc.measurable) htight
    (ℓ := Matrix.trace) (by fun_prop) (Noise.stable_tendsto_noiseRho hγ)
  have hinner (t : ℝ≥0) (ω : Ω) : inner ℝ u (WithLp.toLp 2 fun p : Fin 1 × Fin d × Fin d =>
      (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t f ω p.2.1 p.2.2) =
      (noiseRho d (β ^ 2) t)⁻¹ * (sepM E' t f ω).trace := by
    simp [u, PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, Finset.mul_sum, mul_comm]
  have hV (ω : Ω) : u.ofLp ⬝ᵥ noiseCov d (β ^ 2) k₀ (fun _ : Fin 1 => f) (ν ω) (dens ω) *ᵥ u.ofLp =
      noiseConst d (β ^ 2) k₀ / d * ∫ x, f x ^ 2 ∂ν ω := by
    rw [Noise.quadForm_noiseCov (hν.1 ω) (fun _ => hfc) (fun _ => hfs) u]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hΦ : (Matrix.of fun i j => ∑ a : Fin 1, u.ofLp (a, i, j) * f x) =
        f x • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      simp [u, Matrix.one_apply]
    simp only [hΦ, frob, transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.one_mul,
      Matrix.smul_mul, Matrix.trace_smul, (hν.1 ω).trace_eq_one x, smul_eq_mul, mul_one, sq]
  simp only [hinner, hV, Complex.ofReal_one, one_mul] at hlim
  have hcd : 0 < noiseConst d (β ^ 2) k₀ / d := div_pos hc (by linarith)
  have hae := Noise.stable_ae_eq_zero_of_integral_exp_eq_one (P := P)
    (V := fun ω => noiseConst d (β ^ 2) k₀ / d * ∫ x, f x ^ 2 ∂ν ω)
    (fun ω => mul_nonneg hcd.le (integral_nonneg fun x => sq_nonneg _))
    (tendsto_nhds_unique hlim hone)
  exact Noise.stable_not_ae_integral_sq_eq_zero hd hk₀ hX hβ (Noise.stable_energyExponent_lt hγ')
    hν hfc hfs hf0 hf (hae.mono fun ω h => (mul_eq_zero.1 h).resolve_left hcd.ne')

end MatrixChaos.Provider
