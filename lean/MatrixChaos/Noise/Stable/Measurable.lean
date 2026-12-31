module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.noiseCov
public import MatrixChaos.Frozen.Defs.sepM
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Kernel.K2

/-! # Measurability of `M_t(f)` and of the mixture covariance `noiseCov … (ν ω) (dens ω)`

*Matrix multiplicative chaos*, proof of Theorem 4.6(i): in `tendsto_integral_mul_sepM_stable` the
limit is a Bochner integral, so the random covariance `S ω = noiseCov … (ν ω) (dens ω)` must be a.e.
measurable. `IsEnergyLimit` only gives `𝓜_∞` as an almost sure limit of the measurable `𝓜_n(f)`,
hence the a.e. statements. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The Lebesgue integral of a jointly measurable matrix field is measurable in the parameter. -/
theorem stable_measurable_matrixIntegral {G : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : Measurable (Function.uncurry G)) : Measurable fun ω => matrixIntegral volume (G ω) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (StronglyMeasurable.integral_prod_right (f := fun ω x => G ω x i j)
      (hG.eval.eval).stronglyMeasurable).measurable

/-- `M_t(f)` is measurable in `ω` for a jointly measurable version. -/
theorem stable_measurable_sepM {hX : IsSepNoise P X (1 / 2) (1 / 2) k₀}
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) : Measurable (sepM E' t f) :=
  stable_measurable_matrixIntegral (G := fun ω x => f x • E' t ω x)
    ((hf.comp measurable_snd).smul (hE'.1 t))

/-- `𝓜_t(f)` is measurable in `ω` for a jointly measurable version. -/
theorem stable_measurable_energyM {hX : IsSepNoise P X (1 / 2) (1 / 2) k₀}
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) : Measurable (energyM (1 / 2) (1 / 2) β E' t f) := by
  refine stable_measurable_matrixIntegral (G := fun ω x => f x • energyDensity (1 / 2) (1 / 2) β E' t ω x) ?_
  have h := hE'.1 t
  have hgram : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      (E' t p.1 p.2)ᵀ * E' t p.1 p.2 :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun k _ =>
        ((h.eval (a := k)).eval (a := i)).mul ((h.eval (a := k)).eval (a := j))
  have hden : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      energyDensity (1 / 2) (1 / 2) β E' t p.1 p.2 :=
    hgram.const_smul (Real.exp (-(tensorC (1 / 2) (1 / 2) * β ^ 2 * t)))
  exact (hf.comp measurable_snd).smul hden

/-- For `f ∈ C_c`, `ω ↦ ∫ f d𝓜_∞` is a.e. measurable: it is an a.s. limit of the `𝓜_n(f)`. -/
theorem stable_aemeasurable_matrixIntegral_dens (hd : 2 ≤ d) {hX : IsSepNoise P X (1 / 2) (1 / 2) k₀}
    (hk : SatisfiesK2 k₀ 1 φ) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (i j : Fin d) :
    AEMeasurable (fun ω => (matrixIntegral (ν ω) fun x => f x • dens ω x) i j) P := by
  obtain ⟨E'', hE''⟩ := exists_isContJointVersion_sepChaos hd (by norm_num) (by norm_num)
    (by simp) (SatisfiesK2.satisfiesK1 hd hk) (Kernel.k2_apply_zero hk) hX β
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => energyM (1 / 2) (1 / 2) β E'' n f ω i j)
    (fun n => ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (stable_measurable_energyM hE''.2.2 n hfc.measurable))).aemeasurable) ?_
  filter_upwards [hν.2 E'' hE''] with ω hω
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((hω f hfc hfs).comp tendsto_natCast_atTop_atTop) i) j)

/-- The random covariance of the Gaussian mixture is a.e. measurable. -/
theorem stable_aemeasurable_noiseCov (hd : 2 ≤ d) {hX : IsSepNoise P X (1 / 2) (1 / 2) k₀}
    (hk : SatisfiesK2 k₀ 1 φ) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfc : ∀ a, Continuous (f a)) (hfs : ∀ a, HasCompactSupport (f a)) (γ : ℝ) :
    AEMeasurable (fun ω => noiseCov d γ k₀ f (ν ω) (dens ω)) P := by
  refine aemeasurable_pi_iff.2 fun p => aemeasurable_pi_iff.2 fun q => ?_
  simp only [noiseCov, Matrix.of_apply]
  refine AEMeasurable.const_mul ?_ _
  by_cases h : p.2.1 = q.2.1
  · simp only [h, ite_true]
    exact stable_aemeasurable_matrixIntegral_dens hd hk hν
      ((hfc p.1).mul (hfc q.1)) ((hfs q.1).mul_left) p.2.2 q.2.2
  · simp only [h, ite_false]
    exact aemeasurable_const

end MatrixChaos.Noise
