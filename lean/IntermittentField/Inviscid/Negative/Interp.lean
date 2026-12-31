module

public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Fractional.BesselNorm

/-!
# Interpolation of negative Sobolev norms (`(e.inv.interpolate)`, Hölder step)

`sections/07-inviscid.tex:164-167`. On SS's Bessel carrier `HasSobolevNormLE`, a function bounded in
`H^{-s₁}` and in `H^{-1}` is bounded in `H^{-s}`, `s = s₁ + θ(1 - s₁)`, by the geometric mean of the
two bounds (Hölder's inequality for the Fourier integrals).
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform Homogenization
open scoped ENNReal

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

/-- The two representatives of a function in the Bessel carrier are the same `L²` element. -/
theorem ivneg_unique_lp {d : ℕ} {f : Vec d → ℝ}
    {u u' : Lp ℂ 2 (volume : Measure (Eucl d))}
    (hu : ∀ᵐ x ∂(volume : Measure (Eucl d)), u x = Complex.ofReal (f (WithLp.ofLp x)))
    (hu' : ∀ᵐ x ∂(volume : Measure (Eucl d)), u' x = Complex.ofReal (f (WithLp.ofLp x))) :
    u = u' :=
  Lp.ext (hu.mp (hu'.mono fun _ h' h ↦ h.trans h'.symm))

/-- **Interpolation** (Hölder for the Fourier integrals): `‖g‖_{H^{-s}} ≤ ‖g‖_{H^{-s₁}}^{1-θ}
‖g‖_{H^{-1}}^θ` for `s = s₁ + θ(1 - s₁)`, `0 < θ < 1`. -/
theorem ivneg_interpolate {d : ℕ} {g : Vec d → ℝ} {s₁ s θ A B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hs : s = s₁ + θ * (1 - s₁))
    (hA : SpontaneousStochasticity.HasSobolevNormLE (-s₁) g A)
    (hB : SpontaneousStochasticity.HasSobolevNormLE (-1) g B) :
    SpontaneousStochasticity.HasSobolevNormLE (-s) g (A ^ (1 - θ) * B ^ θ) := by
  obtain ⟨u, v, hu, hv, hvA⟩ := hA
  obtain ⟨u', v', hu', hv', hvB⟩ := hB
  obtain rfl := ivneg_unique_lp hu hu'
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hvA
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hvB
  have h1 := (SpontaneousStochasticity.Fractional.exists_besselPotential_eq_lp_norm_le_iff (-s₁) u hA0).1
    ⟨v, hv, hvA⟩
  have h2 := (SpontaneousStochasticity.Fractional.exists_besselPotential_eq_lp_norm_le_iff (-1) u hB0).1
    ⟨v', hv', hvB⟩
  have hC : 0 ≤ A ^ (1 - θ) * B ^ θ := by positivity
  obtain ⟨v'', hv'', hn⟩ :=
    (SpontaneousStochasticity.Fractional.exists_besselPotential_eq_lp_norm_le_iff (-s) u hC).2 (by
      set w : (Eucl d) → ℝ≥0∞ := fun x ↦ ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) with hw
      have hwm : Measurable w := (Lp.stronglyMeasurable (𝓕 u)).measurable.enorm.pow_const _
      let f1 : (Eucl d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s₁)) * w x
      let f2 : (Eucl d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) * w x
      have hm1 : Measurable f1 := (by fun_prop : Measurable fun x : Eucl d ↦
        ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s₁))).mul hwm
      have hm2 : Measurable f2 := (by fun_prop : Measurable fun x : Eucl d ↦
        ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-1 : ℝ))).mul hwm
      have hpt : ∀ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s)) * w x =
          f1 x ^ (1 - θ) * f2 x ^ θ := by
        intro x
        have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
        have a1 : ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s)) =
            ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s₁)) ^ (1 - θ) *
              ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ^ θ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (x := (1 + ‖x‖ ^ 2) ^ (-s₁)) (by positivity)
              (by linarith : 0 ≤ 1 - θ),
            ENNReal.ofReal_rpow_of_nonneg (x := (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) (by positivity) hθ0.le,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
            ← Real.rpow_add hp]
          congr 2
          rw [hs]
          ring
        have a2 : w x = w x ^ (1 - θ) * w x ^ θ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0.le, show 1 - θ + θ = 1 by ring,
            ENNReal.rpow_one]
        calc _ = (ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s₁)) ^ (1 - θ) *
              ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ^ θ) * (w x ^ (1 - θ) * w x ^ θ) := by
              rw [← a1, ← a2]
          _ = _ := by
              simp only [f1, f2]
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
              ring
      have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
        rw [Real.holderConjugate_iff]
        refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
        field_simp
        ring
      calc _ = ∫⁻ x, f1 x ^ (1 - θ) * f2 x ^ θ := lintegral_congr fun x ↦ hpt x
        _ ≤ (∫⁻ x, (f1 x ^ (1 - θ)) ^ (1 / (1 - θ))) ^ (1 / (1 / (1 - θ))) *
            (∫⁻ x, (f2 x ^ θ) ^ (1 / θ)) ^ (1 / (1 / θ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq (hm1.pow_const _).aemeasurable (hm2.pow_const _).aemeasurable
        _ ≤ (ENNReal.ofReal A ^ 2) ^ (1 - θ) * (ENNReal.ofReal B ^ 2) ^ θ := by
          have e1 : ∀ x, (f1 x ^ (1 - θ)) ^ (1 / (1 - θ)) = f1 x := fun x ↦ by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
          have e2 : ∀ x, (f2 x ^ θ) ^ (1 / θ) = f2 x := fun x ↦ by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
          simp_rw [e1, e2, one_div_one_div]
          exact mul_le_mul (ENNReal.rpow_le_rpow h1 (by linarith)) (ENNReal.rpow_le_rpow h2 hθ0.le) (by positivity) (by positivity)
        _ = _ := by
          have key : ∀ a : ℝ, 0 ≤ a → ∀ t : ℝ, (a ^ 2) ^ t = (a ^ t) ^ 2 := fun a ha t ↦ by
            rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha,
              Real.rpow_natCast]
          rw [← ENNReal.ofReal_pow hA0, ← ENNReal.ofReal_pow hB0, ENNReal.ofReal_rpow_of_nonneg
            (by positivity) (by linarith), ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hC, mul_pow,
            key A hA0, key B hB0])
  exact ⟨u, v'', hu, hv'', hn⟩
