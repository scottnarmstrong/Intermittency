module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.noiseCov
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.sepM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import MatrixChaos.Common.Stable.CharFun
import MatrixChaos.Frozen.noiseConst_pos
import MatrixChaos.Noise.CLT.CharFun
import MatrixChaos.Noise.Stable.Measurable
import MatrixChaos.Noise.Stable.Psd

/-! # Theorem 4.6(i), stable convergence (`tendsto_integral_mul_sepM_stable`)

`sections/10-pf-noise.tex:34–55` (Step 1). The characteristic functions converge against every
bounded `𝓕_s`-measurable `ζ` (`tendsto_condExp_charFun_sepM`, Steps 2–4); the criterion
`tendsto_integral_mul_of_charFun` upgrades this to `𝓕_∞`-stable convergence. The random covariance
is a.e. measurable and positive semidefinite (`Noise/Stable/Measurable`, `Noise/Stable/Psd`), so the
Bochner integral of the limit is not a junk value. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.6(i), (e.noise.clt), (e.noise.cov): let `d ≤ γ < d(d + 2)/2` and
`f_1, …, f_m ∈ C_c(ℝ^d)`. As `t → ∞`,
`ρ_t⁻¹ (M_t(f_1), …, M_t(f_m)) → (c_{γ,k₀}/d)^{1/2} (𝐖_∞(f_1), …, 𝐖_∞(f_m))` `𝓕_∞`-stably, where
given `𝓕_∞` the family `𝐖_∞` is centred Gaussian with
`E[𝐖_∞(f)_ij 𝐖_∞(g)_kl | 𝓕_∞] = δ_ik ∫ f g d(𝓜_∞)_jl`; `𝓜_∞` is the limit of Theorem 4.5(iii),
`M_t` is formed from any jointly measurable version. -/
theorem tendsto_integral_mul_sepM_stable (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hγ' : β ^ 2 < d * (d + 2) / 2) (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfc : ∀ a, Continuous (f a)) (hfs : ∀ a, HasCompactSupport (f a)) {ζ : Ω → ℝ}
    (hζm : StronglyMeasurable[⨆ t, augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) t] ζ)
    (hζb : ∃ C, ∀ ω, |ζ ω| ≤ C) (g : EuclideanSpace ℝ (Fin m × Fin d × Fin d) →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, ζ ω * g (WithLp.toLp 2 fun p : Fin m × Fin d × Fin d =>
        (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t (f p.1) ω p.2.1 p.2.2) ∂P) atTop
      (𝓝 (∫ ω, ζ ω * ∫ z, g z
        ∂(multivariateGaussian 0 (noiseCov d (β ^ 2) k₀ f (ν ω) (dens ω))) ∂P)) :=
  tendsto_integral_mul_of_charFun (augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)))
    (Z := fun t ω => WithLp.toLp 2 fun p : Fin m × Fin d × Fin d =>
      (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t (f p.1) ω p.2.1 p.2.2)
    (fun t => ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p : Fin m × Fin d × Fin d =>
      measurable_const.mul (((measurable_pi_apply p.2.2).comp ((measurable_pi_apply p.2.1).comp
        (Noise.stable_measurable_sepM hE' t (hfc p.1).measurable))))) : Measurable _).aemeasurable)
    (Noise.stable_aemeasurable_noiseCov hd hk₀ hν hfc hfs _)
    (ae_of_all _ fun ω => Noise.stable_posSemidef_noiseCov (hν.1 ω) hfc hfs
      (noiseConst_pos hd hk₀ hrad hγ).le)
    (fun _ _ hζm hζb u => Noise.tendsto_condExp_charFun_sepM hX hd hk₀ hrad hγ hγ' hE' hν hfc hfs
      hζm hζb u) hζm hζb g

end MatrixChaos.Provider
