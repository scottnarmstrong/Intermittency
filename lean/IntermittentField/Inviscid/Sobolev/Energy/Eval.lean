module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.Close.RealBesselTests

/-!
# Evaluation of a distribution of `H^{-θ}` on real tests of `H^θ`

`sections/07-inviscid.tex:190-194, 222-225, 244`. If `J ∈ 𝓢'` has `J^{-θ} J = Z ∈ L²` and `φ` is a Schwartz
function with `J^θ φ = q ∈ L²`, then `J(φ) = ∫ Z q` (`ivsob_dist_eval`, the pairing between `H^{-θ}` and `H^θ`
without conjugation); for real smooth compactly supported `φ` also `Re J(φ) = Re ⟪Z, q⟫`
(`ivsob_dist_re_eval`).
-/

public section

open MeasureTheory TemperedDistribution
open scoped SchwartzMap ComplexInnerProductSpace

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The unconjugated `L²` pairing `∫ Z q` is the inner product with the conjugate of `Z`. -/
theorem ivsob_integral_eq_inner (Z q : L2 d) :
    ∫ x, Z x * q x = ⟪Complex.conjCLE.toContinuousLinearMap.compLp Z, q⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp Z] with x hx
  rw [RCLike.inner_apply]
  simp [hx, mul_comm]

/-- **`J(φ) = ∫ Z q`** for `J^{-θ} J = Z` and `J^θ φ = q` in `L²` (07:190-194). -/
theorem ivsob_dist_eval {θ : ℝ} {J : 𝓢'(Eucl d, ℂ)} {Z : L2 d}
    (hJ : besselPotential (Eucl d) ℂ (-θ) J = Lp.toTemperedDistribution Z) (φ : 𝓢(Eucl d, ℂ))
    (q : L2 d)
    (hq : besselPotential (Eucl d) ℂ θ (Lp.toTemperedDistribution (φ.toLp 2 volume)) =
      Lp.toTemperedDistribution q) :
    J φ = ∫ x, Z x * q x := by
  have hJ' := (besselPotential_neg_apply_eq_iff θ J _).1 hJ
  have hZ : Lp.toTemperedDistribution Z = Lp.toTemperedDistribution
      (Complex.conjCLE.toContinuousLinearMap.compLp (Complex.conjCLE.toContinuousLinearMap.compLp Z)) := by
    congr 1
    ext1
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
      (Complex.conjCLE.toContinuousLinearMap.compLp Z),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp Z] with x h1 h2
    rw [h1]
    simp [h2]
  rw [← hJ', hZ, SpontaneousStochasticity.Domain.domain_bessel_conj_lp_eval, ivsob_integral_eq_inner]
  rw [SpontaneousStochasticity.Domain.domain_bessel_schwartz_toLp] at hq
  have hqq : q = (SchwartzMap.fourierMultiplierCLM ℂ
      ((fun x : Eucl d => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (θ / 2)))) φ).toLp 2 volume :=
    ((LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (Eucl d)) 2)).toLinearMap) hq).symm
  rw [hqq]

/-- **Evaluation on a real smooth test** (07:244): `J(φ) = ∫ Z q` and `Re J(φ) = Re ⟪Z, q⟫`. -/
theorem ivsob_dist_re_eval {θ : ℝ} {J : 𝓢'(Eucl d, ℂ)} {Z : L2 d}
    (hJ : besselPotential (Eucl d) ℂ (-θ) J = Lp.toTemperedDistribution Z) {φ : (Eucl d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) {S q : L2 d}
    (hS : (S : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (φ x))
    (hq : besselPotential (Eucl d) ℂ θ (Lp.toTemperedDistribution S) = Lp.toTemperedDistribution q) :
    let φC := (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
    J φC = ∫ x, Z x * q x ∧ (J φC).re = (⟪Z, q⟫ : ℂ).re := by
  intro φC
  have hSL : S = φC.toLp 2 volume := by
    ext1
    exact hS.trans (SchwartzMap.coeFn_toLp φC 2 volume).symm
  rw [hSL] at hq
  refine ⟨ivsob_dist_eval hJ φC q hq, ?_⟩
  have hreal : ∀ x, (starRingEnd ℂ) (φC x) = φC x := fun x ↦ Complex.conj_ofReal _
  have hqq : q = (SchwartzMap.fourierMultiplierCLM ℂ
      ((fun x : Eucl d => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (θ / 2)))) φC).toLp 2 volume := by
    rw [SpontaneousStochasticity.Domain.domain_bessel_schwartz_toLp] at hq
    exact ((LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (Eucl d)) 2)).toLinearMap) hq).symm
  rw [SpontaneousStochasticity.Domain.domain_bessel_real_test_eval θ J Z hJ φC hreal, hqq]

end IntermittentField
