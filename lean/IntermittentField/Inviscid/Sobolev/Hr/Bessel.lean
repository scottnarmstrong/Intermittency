module

public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import IntermittentField.Inviscid.Sobolev.Hr.Dilate
import SpontaneousStochasticity.Fractional.BesselNorm

/-!
# Dilation invariance of the Bessel carrier

`f ∈ H^r(ℝ^d)` implies `f(c ·) ∈ H^r(ℝ^d)` for `c > 0`, for SS's carrier `HasSobolevNormLE`
(Plancherel and `(1 + c²|y|²)^r ≤ B^{|r|} (1 + |y|²)^r`). Used to transport `H^r(□_0)` to `H^r(□_m)`
through the exact scaling (e.A.scaling) (`sections/07-inviscid.tex:181-182`).
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform Homogenization SpontaneousStochasticity SpontaneousStochasticity.Fractional
open scoped ENNReal

/-- The weight comparison `(1 + c²t)^r ≤ B^{|r|} (1 + t)^r`, `B = max (c²) (c⁻²)`. -/
private theorem ivsob_weight_le (r c t : ℝ) (hc : c ≠ 0) (ht : 0 ≤ t) :
    (1 + c ^ 2 * t) ^ r ≤ (max (c ^ 2) ((c ^ 2)⁻¹)) ^ |r| * (1 + t) ^ r := by
  set B := max (c ^ 2) ((c ^ 2)⁻¹)
  have hc2 : 0 < c ^ 2 := by positivity
  have hB1 : 1 ≤ B := by
    rcases le_total 1 (c ^ 2) with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ hc2).2 h |>.trans (le_max_right _ _)
  have h1t : 0 < 1 + t := by linarith
  have hup : 1 + c ^ 2 * t ≤ B * (1 + t) := by
    have : c ^ 2 ≤ B := le_max_left _ _
    nlinarith
  have hlo : B⁻¹ * (1 + t) ≤ 1 + c ^ 2 * t := by
    have : (c ^ 2)⁻¹ ≤ B := le_max_right _ _
    have h3 : B⁻¹ ≤ c ^ 2 := by
      rw [inv_le_comm₀ (by linarith) hc2]; exact this
    have h4 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    nlinarith
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, ← Real.mul_rpow (by linarith) h1t.le]
    exact Real.rpow_le_rpow (by positivity) hup hr
  · rw [abs_of_nonpos hr]
    calc (1 + c ^ 2 * t) ^ r ≤ (B⁻¹ * (1 + t)) ^ r :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlo hr
      _ = B ^ (-r) * (1 + t) ^ r := by
          rw [Real.mul_rpow (by positivity) h1t.le, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]


variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := 𝔼) ℂ 2 volume

/-- Weighted Fourier energy of a dilate: `∫ (1+|x|²)^r |𝓕w|² ≤ K ∫ (1+|y|²)^r |𝓕u|²`. -/
private theorem ivsob_lintegral_dilate (r : ℝ) (u w : L²) {c : ℝ} (hc : 0 < c)
    (hF : ∀ᵐ ξ ∂(volume : Measure 𝔼), (𝓕 w : L²) ξ =
      ((|c| ^ Module.finrank ℝ 𝔼)⁻¹ : ℝ) • (𝓕 u : L²) (c⁻¹ • ξ)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ r) * ‖(𝓕 w : L²) x‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ r) * ‖(𝓕 u : L²) x‖ₑ ^ (2 : ℕ) := by
  set n := Module.finrank ℝ 𝔼 with hn
  set B := max (c ^ 2) ((c ^ 2)⁻¹)
  set k : ℝ := (|c| ^ n)⁻¹ with hk
  have hc0 : c ≠ 0 := hc.ne'
  let G : 𝔼 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal k ^ 2 *
    (ENNReal.ofReal ((1 + ‖c • y‖ ^ 2) ^ r) * ‖(𝓕 u : L²) y‖ₑ ^ (2 : ℕ))
  have h1 : (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ r) * ‖(𝓕 w : L²) x‖ₑ ^ (2 : ℕ)) =
      ∫⁻ x, G (c⁻¹ • x) := by
    refine lintegral_congr_ae (hF.mono fun x hx ↦ ?_)
    simp only [G, hx, enorm_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ k), smul_inv_smul₀ hc0]
    ring
  have hmeas : AEMeasurable G (Measure.map (fun x : 𝔼 ↦ c⁻¹ • x) volume) := by
    refine AEMeasurable.const_mul (AEMeasurable.mul (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable ?_) _
    exact ((Lp.stronglyMeasurable _).measurable.enorm.pow_const 2).aemeasurable
  have h2 : ∫⁻ x, G (c⁻¹ • x) = ENNReal.ofReal (|((c⁻¹) ^ n)⁻¹|) * ∫⁻ y, G y := by
    rw [← lintegral_map' hmeas (measurable_const_smul _).aemeasurable, Measure.map_addHaar_smul _ (inv_ne_zero hc0),
      lintegral_smul_measure, smul_eq_mul]
  have hpt (y : 𝔼) : G y ≤ ENNReal.ofReal (k ^ 2 * B ^ |r|) *
      (ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ r) * ‖(𝓕 u : L²) y‖ₑ ^ (2 : ℕ)) := by
    have hw := ivsob_weight_le r c (‖y‖ ^ 2) hc0 (by positivity)
    have hn2 : ‖c • y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle : ENNReal.ofReal ((1 + c ^ 2 * ‖y‖ ^ 2) ^ r) ≤
        ENNReal.ofReal (B ^ |r|) * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hw
    calc G y ≤ ENNReal.ofReal k ^ 2 * ((ENNReal.ofReal (B ^ |r|) * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ r)) *
          ‖(𝓕 u : L²) y‖ₑ ^ (2 : ℕ)) := by simp only [G, hn2]; gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]; ring
  refine ⟨|c| ^ n * (k ^ 2 * B ^ |r|), by positivity, ?_⟩
  rw [h1, h2, ENNReal.ofReal_mul (by positivity)]
  have : |((c⁻¹) ^ n)⁻¹| = |c| ^ n := by rw [inv_pow, inv_inv, abs_pow]
  rw [this, mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hpt


/-- **Dilation invariance of `H^r(ℝ^d)`** (SS's Bessel carrier): `f ∈ H^r` implies `f(c ·) ∈ H^r`. -/
theorem ivsob_hasSobolevNormLE_dilate {r C c : ℝ} {f : Vec d → ℝ} (hc : 0 < c)
    (h : HasSobolevNormLE r f C) : ∃ C', HasSobolevNormLE r (fun x ↦ f (c • x)) C' := by
  obtain ⟨u, v, hu, hv, hn⟩ := h
  have hC : 0 ≤ C := (norm_nonneg v).trans hn
  obtain ⟨w, hw⟩ := ivsob_exists_dilate u hc.ne'
  obtain ⟨h0, hh0⟩ := ivsob_exists_dilate (𝓕 u : L²) (inv_ne_zero hc.ne')
  set k : ℝ := (|c| ^ Module.finrank ℝ 𝔼)⁻¹
  have hF := ivsob_fourier_dilate u w (k • h0) hc.ne' hw (by
    filter_upwards [Lp.coeFn_smul k h0, hh0] with x h1 h2
    rw [h1, Pi.smul_apply, h2])
  obtain ⟨K, hK, hKle⟩ := ivsob_lintegral_dilate r u w hc (by
    filter_upwards [Lp.coeFn_smul k h0, hh0] with x h1 h2
    rw [hF, h1, Pi.smul_apply, h2])
  have hE := ((exists_besselPotential_eq_lp_norm_le_iff r u hC).1 ⟨v, hv, hn⟩)
  obtain ⟨v', hv', hv'n⟩ := (exists_besselPotential_eq_lp_norm_le_iff r w
    (by positivity : 0 ≤ Real.sqrt K * C)).2 (by
      refine hKle.trans ?_
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt hK]
      gcongr)
  have hq : Measure.QuasiMeasurePreserving (fun x : 𝔼 ↦ c • x) volume volume :=
    ⟨measurable_const_smul c, by
      rw [Measure.map_addHaar_smul _ hc.ne']; exact Measure.smul_absolutelyContinuous⟩
  refine ⟨_, w, v', ?_, hv', hv'n⟩
  filter_upwards [hw, hq.ae hu] with x h1 h2
  rw [h1]
  simpa using h2

end IntermittentField
