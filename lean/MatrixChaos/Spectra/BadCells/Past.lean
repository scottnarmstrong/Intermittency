module

public import MatrixChaos.Frozen.Defs.closedCube
public import MatrixChaos.Spectra.Flow
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Spectra.Moments.Cube
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Spectra.Tilt.CubeGeometry

/-! # Weights of the past (`12-spectra.tex:141`)

A bound for the integrals of a function over the events of the past extends to the weights which are
measurable for the past. With Hölder's inequality for the measure of such a weight this replaces
the conditional Hölder inequality in Step 3 of the proof of Lemma 12.8. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

section Weight

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If the integral of `f` over every event of the past is at most `c` times its probability, then
this holds for every weight measurable for the past. -/
theorem lintegral_pastWeight_mul_le (hm : m ≤ mΩ) [IsFiniteMeasure P] {f : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : AEMeasurable f P) (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, f ω ∂P ≤ c * P A)
    {Y : Ω → ℝ≥0∞} (hY : Measurable[m] Y) : ∫⁻ ω, Y ω * f ω ∂P ≤ c * ∫⁻ ω, Y ω ∂P := by
  have hle : (P.withDensity f).trim hm ≤ c • P.trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA), Measure.smul_apply,
      trim_measurableSet_eq hm hA, smul_eq_mul]
    exact h A hA
  calc
    _ = ∫⁻ ω, Y ω ∂P.withDensity f := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hf (hY.mono hm le_rfl).aemeasurable]
      exact lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ ω, Y ω ∂(P.withDensity f).trim hm := (lintegral_trim hm hY).symm
    _ ≤ ∫⁻ ω, Y ω ∂(c • P.trim hm) := lintegral_mono' hle le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_trim hm hY, smul_eq_mul]

/-- Hölder's inequality on an event, for the measure of a weight. -/
theorem lintegral_weight_indicator_le {Y Z : Ω → ℝ≥0∞} (hY : Measurable Y) (hZ : AEMeasurable Z P)
    {H : Set Ω} (hH : NullMeasurableSet H P) {s : ℝ} (hs : 1 < s) :
    ∫⁻ ω in H, Y ω * Z ω ∂P ≤
      (∫⁻ ω, Y ω * Z ω ^ s ∂P) ^ (1 / s) * (∫⁻ ω in H, Y ω ∂P) ^ (1 - 1 / s) := by
  have hs0 : 0 < s := one_pos.trans hs
  have hac := withDensity_absolutelyContinuous P Y
  have hpq := Real.HolderConjugate.conjExponent hs
  have hH' : NullMeasurableSet H (P.withDensity Y) := hH.mono_ac hac
  have h1 : AEMeasurable (H.indicator fun _ => (1 : ℝ≥0∞)) (P.withDensity Y) :=
    aemeasurable_const.indicator₀ hH'
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.withDensity Y) hpq (hZ.mono_ac hac) h1
  have hq : 1 / s.conjExponent = 1 - 1 / s := by
    rw [Real.conjExponent]
    field_simp
  have hq0 : 0 < s.conjExponent := hpq.symm.pos
  have he (ω : Ω) : H.indicator (fun _ => (1 : ℝ≥0∞)) ω ^ s.conjExponent =
      H.indicator (fun _ => 1) ω := by
    by_cases hω : ω ∈ H <;> simp [hω, hq0]
  have hw {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
      ∫⁻ ω, f ω ∂P.withDensity Y = ∫⁻ ω, Y ω * f ω ∂P :=
    lintegral_withDensity_eq_lintegral_mul₀ hY.aemeasurable hf
  have hset (f : Ω → ℝ≥0∞) (ω : Ω) : Y ω * (f ω * H.indicator (fun _ => 1) ω) =
      H.indicator (fun ω => Y ω * f ω) ω := by
    by_cases hω : ω ∈ H <;> simp [hω]
  have h1P : AEMeasurable (H.indicator fun _ => (1 : ℝ≥0∞)) P := aemeasurable_const.indicator₀ hH
  simp only [he, hq, Pi.mul_apply] at h
  rw [hw (f := fun ω => Z ω * H.indicator (fun _ => 1) ω) (hZ.mul h1P), hw (hZ.pow_const s),
    hw h1P] at h
  simp only [hset, lintegral_indicator₀ hH] at h
  have h2 : ∫⁻ ω, Y ω * H.indicator (fun _ => 1) ω ∂P = ∫⁻ ω in H, Y ω ∂P := by
    rw [← lintegral_indicator₀ hH]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ H <;> simp [hω]
  rwa [h2] at h

end Weight

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The conditional law of the restarted measure transfers a bound for a function of the normalized
mass of a cube from the tilted measures to the restarted one, on every event of the past. -/
theorem setLIntegral_restart_cube_le {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
    {θ : Fin d → ℝ} {G : ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G) (n : ℕ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {b : ℝ≥0∞}
    (hb : ∀ Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, Measurable Ξ →
      (∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) →
      ∀ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ →
        let R := closedCube (Real.exp n • a) (Real.exp n * r) (mul_pos (Real.exp_pos _) hr)
        ∫⁻ ω, G (τ ω R / volume R) ∂P ≤ b)
    {ℱ : Filtration ℝ≥0 mΩ} {σn : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ρ : Ω × Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {Ξn : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hρ : ∀ᵐ ω ∂P, IsTiltLimit hX β hd hv0 θ (Ξn ω) fun u => ρ (ω, u))
    (hlaw : ∀ F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞, Measurable F →
      ∃ g : Ω → ℝ≥0∞, Measurable[ℱ n] g ∧
        (∀ᵐ ω ∂P, g ω = ∫⁻ u, F (Measure.map (fun y => Real.exp (-(n : ℝ)) • y)
          (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) • ρ (ω, u))) ∂P) ∧
        ∀ A : Set Ω, MeasurableSet[ℱ n] A → ∫⁻ ω in A, F (σn ω) ∂P = ∫⁻ ω in A, g ω ∂P)
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, G (σn ω (closedCube a r hr) / volume (closedCube a r hr)) ∂P ≤ b * P A := by
  let Q := closedCube a r hr
  have hQ : MeasurableSet Q := measurableSet_tiltCube a hr
  let R := closedCube (Real.exp n • a) (Real.exp n * r) (mul_pos (Real.exp_pos (n : ℝ)) hr)
  let F (τ : Measure (EuclideanSpace ℝ (Fin d))) := G (τ Q / volume Q)
  have hF : Measurable F := hG.comp ((Measure.measurable_coe hQ).div_const _)
  obtain ⟨g, _, hg, hgA⟩ := hlaw F hF
  have hratio (τ : Measure (EuclideanSpace ℝ (Fin d))) :
      F (Measure.map (fun y => Real.exp (-(n : ℝ)) • y)
        (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) • τ)) = G (τ R / volume R) := by
    have hvol : volume Q = ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) * volume R := by
      rw [energyLimit_closedCube_volume, energyLimit_closedCube_volume,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_pow, ← mul_assoc, ← Real.exp_nat_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    simp only [F]
    rw [Measure.map_apply (measurable_const_smul _) hQ, preimage_exp_neg_smul_tiltCube, hvol,
      Measure.smul_apply, smul_eq_mul,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top]
  rw [hgA A hA, ← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hg, hρ] with ω hω ht
  obtain ⟨_, hm, ho, _⟩ := id ht
  rw [hω]
  simp only [hratio]
  exact hb _ hm ho _ ht

end MatrixChaos.Spectra
