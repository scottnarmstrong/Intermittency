module

public import IntermittentField.Inviscid.Negative.Telescope
public import SpontaneousStochasticity.Fractional.FrozenDuality
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Fractional.NormComparison
import SpontaneousStochasticity.Fractional.FrozenCarrier
import IntermittentField.Inviscid.Negative.Cells
import AnomalousScaling.Model.Core.Facts

/-!
# Step 1 of the proof of Theorem 3.1(c): the `H^{-s₁}` bound by duality

`sections/07-inviscid.tex:157-164`. The Gagliardo energy of a Schwartz test function is bounded by its Bessel norm,
and the telescoping bound against such tests is the `H^{-s₁}` bound by SS's Schwartz duality. This is an internal
bound, not the formalization of the `H^{-s}` item of Theorem 3.1(c).
-/

public section

open MeasureTheory Homogenization AnomalousScaling TemperedDistribution
open SpontaneousStochasticity SpontaneousStochasticity.Fractional
open scoped ENNReal SchwartzMap

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "D" => cube (0 : Vec d) 0

/-- The Gagliardo energy of a Schwartz function is bounded by the square of its Bessel norm. -/
theorem ivneg_energy_schwartz (d : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      fractionalEnergy s volume (φ : EuclideanSpace ℝ (Fin d) → ℂ) ≤
        K * ENNReal.ofReal ‖(SchwartzMap.fourierMultiplierCLM ℂ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.ofReal ((1 + ‖y‖ ^ 2) ^ (s / 2))) φ).toLp 2
            volume‖ ^ 2 := by
  let X := EuclideanSpace ℝ (Fin d)
  obtain ⟨K, _, hKt, hcmp⟩ := exists_gagliardo_bessel_comparison (E := X) hs hs'
  refine ⟨K, hKt, fun φ ↦ ?_⟩
  let w (y : X) := Complex.ofReal ((1 + ‖y‖ ^ 2) ^ (s / 2))
  let ψ := SchwartzMap.fourierMultiplierCLM ℂ w φ
  let u := φ.toLp 2 volume
  let v := ψ.toLp 2 volume
  have hv : besselPotential X ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v := by
    have hw : w.HasTemperateGrowth := by unfold w; fun_prop
    change besselPotential X ℂ s ((φ.toLp 2 volume : Lp ℂ 2 volume) : 𝓢'(X, ℂ)) =
      ((ψ.toLp 2 volume : Lp ℂ 2 volume) : 𝓢'(X, ℂ))
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
    exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hw φ
  have hspec := (exists_besselPotential_eq_lp_norm_le_iff s u (norm_nonneg v)).mp ⟨v, hv, le_rfl⟩
  have hd := (hcmp u).1.trans (mul_le_mul_right hspec K)
  have hcoe : (u : X → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
  have henergy : fractionalEnergy s volume (φ : X → ℂ) ≤ fractionalEnergy s volume (u : X → ℂ) := by
    apply lintegral_mono_ae
    filter_upwards [hcoe] with x hx
    apply lintegral_mono_ae
    filter_upwards [hcoe] with y hy
    rw [hx, hy]
  exact henergy.trans ((le_add_self).trans hd)

private theorem ivneg_pairing_eq (φ : 𝓢(Eucl d, ℂ)) (h : Vec d → ℝ) :
    ∫ x : Eucl d, φ x • Complex.ofReal (Set.indicator D h (WithLp.ofLp x)) ∂volume =
      ∫ y in D, φ (WithLp.toLp 2 y) * (h y : ℂ) := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have e1 := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun x : Eucl d ↦ φ x • Complex.ofReal (Set.indicator D h (WithLp.ofLp x)))
  simp only at e1
  rw [← e1, ← integral_indicator (measurableSet_cube 0 0)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ D <;> simp [hy, Set.indicator, smul_eq_mul]

/-- **Step 1 (e.inv.negative), abstract form** (`07-inviscid.tex:157-164`): if the cell projections of
`F` satisfy the coarse bound `‖P_n F‖_{L²(D)} ≤ A 3^{-an/2}` at every scale `n ≤ n₀`, then
`1_D (F - P_{n₀} F)` is bounded in `H^{-s}` by `C A 3^{(s-a/2)n₀}`, with `C` depending only on `d`, `s` and `a`.
(Only the scales `n ≤ n₀` are asked for: a field supported in a cell of scale `-2` has no bound of this size
above that scale, `07-inviscid.tex:291-292`.) -/
theorem ivneg_negative_abstract {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Vec d → ℝ} {A : ℝ} {n₀ : ℤ}, 0 ≤ A → n₀ ≤ 0 →
      MemLp F 2 (volume.restrict D) →
      (∀ n : ℤ, n ≤ n₀ → MemLp (ivneg_avg n fun y ↦ (F y : ℂ)) 2 (volume.restrict D)) →
      (∀ n : ℤ, n ≤ n₀ → Real.sqrt (ivneg_sq (ivneg_avg n fun y ↦ (F y : ℂ))) ≤
        A * ((3 : ℝ) ^ n) ^ (-a / 2)) →
      HasSobolevNormLE (-s)
        (Set.indicator D fun x ↦ F x - (ivneg_avg n₀ (fun y ↦ (F y : ℂ)) x).re)
        (C * A * ((3 : ℝ) ^ n₀) ^ (s - a / 2)) := by
  obtain ⟨K, hKt, hK⟩ := ivneg_energy_schwartz d hs hs1
  have hκ : 0 < s - a / 2 := by linarith
  set dp : ℝ := (d : ℝ) ^ (((d : ℝ) + 2 * s) / 2) with hdp
  set B₀ : ℝ := Real.sqrt (dp * K.toReal) with hB₀
  set c : ℝ := ((3 : ℝ)⁻¹) ^ (-a / 2) with hc
  set r : ℝ := ((3 : ℝ)⁻¹) ^ (s - a / 2) with hr
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hκ
  have hr0 : 0 < 1 - r := by linarith
  refine ⟨B₀ * c / (1 - r), by positivity, fun {F A n₀} hA hn₀ hF hPm hP ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, ivneg_cube_volume]; simp⟩
  set Fc : Vec d → ℂ := fun y ↦ (F y : ℂ) with hFc
  set f : Vec d → ℝ := Set.indicator D fun x ↦ F x - (ivneg_avg n₀ Fc x).re with hf
  have hFcm : MemLp Fc 2 (volume.restrict D) := hF.ofReal
  have hreal : ∀ x ∈ D, ivneg_avg n₀ Fc x = ((ivneg_avg n₀ Fc x).re : ℂ) := fun x hx ↦ by
    rw [ivneg_avg_ofReal hn₀ F hx, Complex.ofReal_re]
  have hfm : MemLp f 2 volume := by
    rw [hf, memLp_indicator_iff_restrict (measurableSet_cube 0 0)]
    exact hF.sub (hPm n₀ le_rfl).re
  have hC0 : 0 ≤ B₀ * c / (1 - r) * A * ((3 : ℝ) ^ n₀) ^ (s - a / 2) := by positivity
  rw [hasSobolevNormLE_negative_iff_schwartz_pairing s hfm hC0]
  intro φ
  rw [ivneg_pairing_eq]
  set N : ℝ := ‖(SchwartzMap.fourierMultiplierCLM ℂ
    (fun y : Eucl d ↦ Complex.ofReal ((1 + ‖y‖ ^ 2) ^ (s / 2))) φ).toLp 2 volume‖ with hN
  set ψ : Vec d → ℂ := fun y ↦ φ (WithLp.toLp 2 y) with hψ
  have hψc : Continuous ψ := φ.continuous.comp (PiLp.continuous_toLp 2 _)
  have hψm : MemLp ψ 2 (volume.restrict D) := by
    refine MemLp.of_bound hψc.aestronglyMeasurable (‖φ.toBoundedContinuousFunction‖)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    exact φ.toBoundedContinuousFunction.norm_coe_le_norm _
  have hψi : Integrable ψ (volume.restrict D) := hψm.integrable (by norm_num)
  have hE : fractionalEnergy s volume (fun x : Eucl d ↦ ψ (WithLp.ofLp x)) ≤
      K * ENNReal.ofReal N ^ 2 := by
    have : (fun x : Eucl d ↦ ψ (WithLp.ofLp x)) = ⇑φ := by
      funext x; simp [hψ]
    rw [this]; exact hK φ
  have hmeas : ∀ n : ℤ, AEStronglyMeasurable (fun x ↦ ψ x - ivneg_avg n ψ x) (volume.restrict D) :=
    fun n ↦ (hψc.measurable.sub (ivneg_measurable_avg n ψ)).aestronglyMeasurable
  have hlint : ∀ n : ℤ, n ≤ 0 → ∫⁻ x in D, ‖ψ x - ivneg_avg n ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal (dp * ((3 : ℝ) ^ n) ^ (2 * s)) * (K * ENNReal.ofReal N ^ 2) :=
    fun n hn ↦ (ivneg_proj_error hs hn hψi).trans (mul_le_mul_right hE _)
  have hlint' : ∀ n : ℤ, n ≤ 0 → ∫⁻ x in D, ‖ψ x - ivneg_avg n ψ x‖ₑ ^ 2 ≠ ⊤ := fun n hn ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hKt.ne (by simp))) (hlint n hn)
  have hQm : ∀ n : ℤ, n ≤ 0 → MemLp (fun x ↦ ψ x - ivneg_avg n ψ x) 2 (volume.restrict D) :=
    fun n hn ↦ ivneg_memLp_of_lintegral (hmeas n) (hlint' n hn)
  have hQ : ∀ n : ℤ, n ≤ 0 → Real.sqrt (ivneg_sq (fun x ↦ ψ x - ivneg_avg n ψ x)) ≤
      (B₀ * N) * ((3 : ℝ) ^ n) ^ s := fun n hn ↦ by
    rw [ivneg_sq_eq (hmeas n)]
    have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
    have hdp0 : 0 ≤ dp := by positivity
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hKt.ne (by simp))) (hlint n hn)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
    refine Real.sqrt_le_iff.2 ⟨by positivity, hle.trans (le_of_eq ?_)⟩
    have e1 : (((3 : ℝ) ^ n) ^ s) ^ 2 = ((3 : ℝ) ^ n) ^ (2 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]; norm_num; ring_nf
    have e2 : B₀ ^ 2 = dp * K.toReal := Real.sq_sqrt (by positivity)
    calc dp * ((3 : ℝ) ^ n) ^ (2 * s) * (K.toReal * N ^ 2)
        = (dp * K.toReal) * N ^ 2 * ((3 : ℝ) ^ n) ^ (2 * s) := by ring
      _ = _ := by rw [← e2, ← e1]; ring
  have key := ivneg_telescope hFcm hψm hA (by positivity) hs hκ hn₀ hPm
    (fun n hn ↦ hQm n (hn.trans hn₀)) hP (fun n hn ↦ hQ n (hn.trans hn₀))
  calc ‖∫ y in D, ψ y * ((F y - (ivneg_avg n₀ Fc y).re : ℝ) : ℂ)‖
      = ‖∫ y in D, (Fc y - ivneg_avg n₀ Fc y) * ψ y‖ := by
        congr 1
        refine setIntegral_congr_fun (measurableSet_cube 0 0) fun y hy ↦ ?_
        rw [mul_comm, Complex.ofReal_sub, ← hreal y hy]
    _ ≤ _ := key.trans (le_of_eq (by simp only [hB₀, hc, hr]; ring))

end IntermittentField
