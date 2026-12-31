module

public import SpontaneousStochasticity.Holderlocal.IndexMoment
public import SpontaneousStochasticity.Holderlocal.DepthMoment
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The joint moment of the local energy and forcing prefactors -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization (Vec originCube)
open Homogenization.Book.Ch02 MeasureTheory Filter CoarseObservables Grad
open Algsuperdiff.Section3
open scoped ENNReal Topology

private theorem lintegral_ofReal_pow32_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {M : ℝ} (hf₀ : ∀ ω, 0 ≤ f ω)
    (h : eLpNorm f 32 μ ≤ ENNReal.ofReal M) :
    ∫⁻ ω, (ENNReal.ofReal (f ω)) ^ (32 : ℕ) ∂μ ≤ (ENNReal.ofReal M) ^ (32 : ℕ) := by
  have hf := (memLp_iff.mpr (h.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    ENNReal.toReal_ofNat] at h
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 32)
  rw [← ENNReal.rpow_mul, show (1 / 32 : ℝ) * 32 = 1 by norm_num, ENNReal.rpow_one] at hh
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ofReal_norm,
    Real.norm_eq_abs, abs_of_nonneg (hf₀ _)] using hh

private theorem prefactor_pow_le (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (X : ℝ≥0∞) :
    (ENNReal.ofReal (C * Real.sqrt L) * X + ENNReal.ofReal (C * (1 + L)) * X) ^ (16 : ℕ) ≤
      (ENNReal.ofReal (2 * C)) ^ (16 : ℕ) *
        (X ^ (32 : ℕ) + 2 ^ (32 : ℕ) * (1 + (ENNReal.ofReal L) ^ (32 : ℕ))) := by
  let Y := ENNReal.ofReal (1 + L)
  have hS : Real.sqrt L ≤ 1 + L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hL]
    nlinarith only [sq_nonneg L, hL]
  have hsum : (ENNReal.ofReal (C * Real.sqrt L) + ENNReal.ofReal (C * (1 + L))) * X ≤
      ENNReal.ofReal (2 * C) * (X * Y) := by
    calc
      _ = ENNReal.ofReal (C * Real.sqrt L + C * (1 + L)) * X := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (2 * C * (1 + L)) * X := mul_le_mul'
        (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hS hC])) le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C)]
        change ENNReal.ofReal (2 * C) * Y * X = _
        rw [mul_assoc, mul_comm Y X]
  have hXY : (X * Y) ^ (16 : ℕ) ≤ X ^ (32 : ℕ) + Y ^ (32 : ℕ) := by
    rcases le_total X Y with h | h
    · exact (pow_le_pow_left' (mul_le_mul' h le_rfl) _).trans (by
        rw [← pow_two, ← pow_mul]; exact le_add_of_nonneg_left zero_le)
    · exact (pow_le_pow_left' (mul_le_mul' le_rfl h) _).trans (by
        rw [← pow_two, ← pow_mul]; exact le_add_of_nonneg_right zero_le)
  have hY : Y ^ (32 : ℕ) ≤ 2 ^ (32 : ℕ) * (1 + (ENNReal.ofReal L) ^ (32 : ℕ)) := by
    by_cases h : L ≤ 1
    · have hY₂ : Y ≤ 2 := by
        change ENNReal.ofReal (1 + L) ≤ 2
        rw [← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [h])
      exact (pow_le_pow_left' hY₂ _).trans (le_mul_of_one_le_right' (by simp))
    · have hY₂ : Y ≤ 2 * ENNReal.ofReal L := by
        change ENNReal.ofReal (1 + L) ≤ _
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [lt_of_not_ge h])
      exact (pow_le_pow_left' hY₂ _).trans (by
        rw [mul_pow]
        exact mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le))
  rw [← add_mul]
  refine (pow_le_pow_left' hsum _).trans ?_
  rw [mul_pow]
  exact mul_le_mul' le_rfl (hXY.trans (add_le_add le_rfl hY))

private theorem prefactor_moment_core {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} {L : Ω → ℝ}
    (hX : Measurable X) (hL : Measurable L) (hL₀ : ∀ ω, 0 ≤ L ω)
    {C A B : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hXA : ∫⁻ ω, X ω ^ (32 : ℕ) ∂μ ≤ ENNReal.ofReal A)
    (hLB : eLpNorm L 32 μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, (ENNReal.ofReal (C * Real.sqrt (L ω)) * X ω +
      ENNReal.ofReal (C * (1 + L ω)) * X ω) ^ (16 : ℕ) ∂μ ≤
        ENNReal.ofReal ((2 * C) ^ (16 : ℕ) * (A + 2 ^ (32 : ℕ) * (1 + B ^ (32 : ℕ)))) := by
  let g (ω : Ω) := (ENNReal.ofReal (L ω)) ^ (32 : ℕ)
  let k := (ENNReal.ofReal (2 * C)) ^ (16 : ℕ)
  have hg : Measurable g := hL.ennreal_ofReal.pow_const _
  have hB' := lintegral_ofReal_pow32_le hL₀ hLB
  have hk : k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ ω, k * (X ω ^ (32 : ℕ) + 2 ^ (32 : ℕ) * (1 + g ω)) ∂μ :=
      lintegral_mono (fun ω => prefactor_pow_le C (L ω) hC (hL₀ ω) (X ω))
    _ = k * ((∫⁻ ω, X ω ^ (32 : ℕ) ∂μ) + 2 ^ (32 : ℕ) * (1 + ∫⁻ ω, g ω ∂μ)) := by
      have hsum : Measurable (fun ω => 1 + g ω) := measurable_const.add hg
      have hsum' : (∫⁻ ω, (1 + g ω) ∂μ) = 1 + ∫⁻ ω, g ω ∂μ := by
        rw [lintegral_add_left (f := fun _ => 1) measurable_const, lintegral_one, measure_univ]
      rw [lintegral_const_mul' _ _ hk, lintegral_add_left (hX.pow_const _),
        lintegral_const_mul _ hsum, hsum']
    _ ≤ k * (ENNReal.ofReal A + 2 ^ (32 : ℕ) * (1 + (ENNReal.ofReal B) ^ (32 : ℕ))) :=
      mul_le_mul' le_rfl (add_le_add hXA (mul_le_mul' le_rfl (add_le_add le_rfl hB')))
    _ = _ := by
      dsimp only [k]
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * C),
        ← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
      have htwo : (2 : ℝ≥0∞) ^ (32 : ℕ) = ENNReal.ofReal ((2 : ℝ) ^ (32 : ℕ)) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [htwo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (32 : ℕ)),
        ← ENNReal.ofReal_add hA (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private theorem prefactor_bound_both {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m : ℤ) (z : Vec d) (ν : {v : ℝ // 0 < v}) {C Creg D B : ℝ}
    (hC : 0 ≤ C) (hCreg₀ : 0 ≤ Creg) (hβ : Creg * Real.sqrt γ < 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hNm : ∫⁻ ω, (holderTileDepthFactor hP ν Creg m z ω) ^ (32 : ℕ) ∂P.toMeasure ≤
      ENNReal.ofReal D)
    (hLm : eLpNorm (holderlocalInverseEllipticity hP ν m z) 32 P.toMeasure ≤ ENNReal.ofReal B) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let R := holderlocalEnergyPrefactor hP ν C Creg m z
    let R₂ := holderlocalForcingPrefactor hP ν C Creg m z
    @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma m U) _ R ∧
    @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma m U) _ R₂ ∧
    (∫⁻ ω, (R ω + R₂ ω) ^ (16 : ℕ) ∂P.toMeasure) ≤
      ENNReal.ofReal ((2 * C) ^ (16 : ℕ) * (D + 2 ^ (32 : ℕ) * (1 + B ^ (32 : ℕ)))) := by
  intro U R R₂
  obtain ⟨hR, hR₂⟩ := measurable_holderlocalPrefactors hP ν C hCreg₀ hβ m z
  have hN := measurable_holderTileDepthFactor hP ν hCreg₀ hβ m z
  have hN' := hN.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hL : Measurable (holderlocalInverseEllipticity hP ν m z) := by
    have hh := measurable_holderlocal_lambdaSq ν m z (by norm_num : (0 : ℝ) < 1 / 4)
      (q := .finite 2) (by norm_num [MultiscaleExponent.IsAdmissible])
    exact (measurable_const.mul hh.inv).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hmom := prefactor_moment_core hN' hL (fun ω =>
    (holderlocalInverseEllipticity_pos hP ν m z ω).le) hC hD hB
    hNm hLm
  exact ⟨hR, hR₂, hmom⟩

/-- The measured prefactors, their joint sixteenth moment and the good-test
bound from sections/04-fixed-cutoff.tex:682 and 699. The hypothesis for `e.cutoff.fc` copies
`SpontaneousStochasticity.Composite.cutoff_fields_own_scale`. -/
theorem holderlocal_prefactors_moments_cond (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (hcutoff :
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
          (hP : ShellLaw d γ cstar P) (r : ℤ) (ν : {v : ℝ // 0 < v})
          (adjoint : Bool) (z : Vec d) (p : ℝ), 1 ≤ p →
          let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
          let μ := if adjoint then shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)
            else shellSkewCoeffLaw P ν.1 hκ
          let M := cutoffABKModel P hP ν
          let T := Cutoff.translateCutoffSample z ∘ (if adjoint then Cutoff.negateCutoffSample else id)
          let S := effectiveDiffusivity P hP r ν
          shellEffectiveConductivity μ = S.1 ∧ Tendsto (shellMeanDefect μ) atTop (𝓝 0) ∧
          shellMeanDefect μ r ≤ C * γ ∧
          eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
            (Cutoff.coefficientCutoffTriadicCoeffFamily M r (T ω)) (1 / 64) S)
            (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal (C * p ^ 4)) :
    ∃ Creg γ₀ : ℝ, 1 ≤ Creg ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧
      ∀ C : ℝ, 0 < C → ∃ A : ℝ, 0 < A ∧
        ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
          (hP : ShellLaw d γ cstar P), γ ≤ γ₀ →
          ∀ (m : ℤ) (z : Vec d) (ν : {v : ℝ // 0 < v}),
            let U := openCube z ((3 : ℝ) ^ (m + 2))
            let R := holderlocalEnergyPrefactor hP ν C Creg m z
            let R₂ := holderlocalForcingPrefactor hP ν C Creg m z
            @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma m U) _ R ∧
            @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma m U) _ R₂ ∧
            (∫⁻ ω, (R ω + R₂ ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal A ∧
            ∀ T : ℝ, 0 < T → ∀ ω : ShellSequence d,
              (effectiveDiffusivity P hP m ν : ℝ) *
                (lambdaSq (originCube d (m + 2)) (1 / 32) (.finite 1)
                  (holderlocalCoeffFamily ν m z ω))⁻¹ ≤ T →
              holderTileDepthFactor hP ν Creg m z ω ≤ 2 →
              R ω + R₂ ω ≤ ENNReal.ofReal (A * (1 + T)) := by
  obtain ⟨B, g₁, hB, hg₁, _, hmL⟩ := holderlocal_index_moment_cond d cstar hcstar hcutoff
  obtain ⟨Creg, g₂, D, hCreg, hg₂, hg₂', hβ₂, hD, hmN⟩ :=
    holderlocal_depth_factor_moment d cstar hcstar
  let γ₀ := min g₁ g₂
  have hCreg₀ := zero_le_one.trans hCreg
  have hc : Creg * Real.sqrt γ₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hCreg₀).trans hβ₂
  refine ⟨Creg, γ₀, hCreg, lt_min hg₁ hg₂, (min_le_right _ _).trans hg₂', hc, ?_⟩
  intro C hC
  let M := (2 * C) ^ (16 : ℕ) * (D + 2 ^ (32 : ℕ) * (1 + B ^ (32 : ℕ)))
  obtain ⟨A, hA, htest⟩ := holderlocal_prefactors_event_bound (d := d)
  let K := max M (A * C)
  have hAC : A * C ≤ K := le_max_right M (A * C)
  have hMK : M ≤ K := le_max_left M (A * C)
  refine ⟨K, (mul_pos hA hC).trans_le hAC, ?_⟩
  intro γ P hP hγ m z ν U R R₂
  have hsmall₁ : γ ≤ g₁ := hγ.trans (min_le_left g₁ g₂)
  have hsmall₂ : γ ≤ g₂ := hγ.trans (min_le_right g₁ g₂)
  have hβ : Creg * Real.sqrt γ < 1 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) hCreg₀).trans hc).trans_lt (by norm_num)
  have hg : 0 < γ := (cutoffABKModel P hP ν).shellPrefix.gamma_pos
  have hN : ∫⁻ ω, (holderTileDepthFactor hP ν Creg m z ω) ^ (32 : ℕ) ∂P.toMeasure ≤
      ENNReal.ofReal D := (hmN hP hsmall₂ m z ν).2
  have hL : eLpNorm (holderlocalInverseEllipticity hP ν m z) 32 P.toMeasure ≤ ENNReal.ofReal B :=
    hmL γ hg hsmall₁ P hP m ν z
  obtain ⟨hR, hR₂, hmom⟩ := prefactor_bound_both hP m z ν hC.le hCreg₀ hβ hD.le hB.le hN hL
  have hmom' : (∫⁻ ω, (R ω + R₂ ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal M := hmom
  refine ⟨hR, hR₂, hmom'.trans (ENNReal.ofReal_le_ofReal hMK), ?_⟩
  intro T hT ω ht hd
  have htbound := htest hP ν C Creg m z T hT ω ht hd
  have hscalar : A * max C 0 * (1 + T) ≤ K * (1 + T) := by
    rw [max_eq_left hC.le]
    exact mul_le_mul_of_nonneg_right hAC (by linarith only [hT])
  exact htbound.trans (ENNReal.ofReal_le_ofReal hscalar)

end SpontaneousStochasticity.Holderlocal
