module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar

/-!
# All moments of the homogenization error (AZ Lemma 5.2(a), Lemma 7.2)

AZ `l.pre.homog`(a): `ℰ_s(□_m; a_m, σ̄_m) ≤ 𝒪_{Γ_2}(C s^{-1}√γ) + 𝒪_{Γ_{1/2}}(e^{-1/(Cγ)})`.  The
Lean statement `homogErrorS_tail_and_moment` has the moment form for `q ≤ (Cγ)^{-1}` only; the
two-term tail gives every moment, with the constant `m_{Γ_2} √p A_1 + m_{Γ_{1/2}} p² A_2`.  Here
the measurable majorant `X = Y⁺ + Z⁺` of `ℰ_{1/4}` is built, with its `L^p` moment for every `p ≥ 1`.
-/

public section

open MeasureTheory Homogenization Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The positive part has the same upper tails (the scale is positive). -/
private theorem ivcoarse_isBigOWith_max_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ψ : ℝ → ℝ} {Y : Ω → ℝ} {A : ℝ} (hA : 0 < A) (h : IndependentSums.IsBigOWith μ Ψ Y A) :
    IndependentSums.IsBigOWith μ Ψ (fun ω ↦ max (Y ω) 0) A := by
  intro t ht
  have hAt : 0 < A * t := mul_pos hA (zero_lt_one.trans_le ht)
  have hset : IndependentSums.upperTailEvent (fun ω ↦ max (Y ω) 0) (A * t) =
      IndependentSums.upperTailEvent Y (A * t) := by
    ext ω
    simp only [IndependentSums.mem_upperTailEvent, lt_max_iff]
    exact ⟨fun h ↦ h.resolve_right (not_lt.2 hAt.le), Or.inl⟩
  rw [hset]
  exact h ht

/-- A one-sided `Γ_σ` tail gives all moments of the positive part. -/
private theorem ivcoarse_moment_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {σ A p : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (hp : 1 ≤ p) (h : IndependentSums.IsBigOWith μ (IndependentSums.gammaSigma σ) Y A) :
    ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ^ p ∂μ ≤
      ENNReal.ofReal ((IndependentSums.gammaMomentConst σ * p ^ σ⁻¹ * A) ^ p) := by
  have := IndependentSums.lintegral_rpow_le_of_isBigOWith_gammaSigma hσ hA hp
    (fun ω ↦ le_max_right (Y ω) 0) (hY.max measurable_const).aemeasurable
    (ivcoarse_isBigOWith_max_zero hA h)
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) this
  exact ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (zero_le_one.trans hp)

theorem ivcoarse_error_majorant (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 1 ≤ p → ∃ R : ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (m : ℤ) (x : Vec d),
        ∃ X : (ℤ → ShellField d) → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧
          (∀ᵐ ω ∂M.P.toMeasure, homogErrorS (1 / 4) 1 x m (coeffField M.nu m ω).toFun
            (sigmaBar M m) ≤ X ω) ∧
          ∫⁻ ω, ENNReal.ofReal (X ω) ^ p ∂M.P.toMeasure ≤ ENNReal.ofReal R := by
  obtain ⟨C, γ₁, hC, hγ₁, h⟩ := Prelim.homogErrorS_tail_and_moment d cstar hc
  refine ⟨min γ₁ (1 / 32), lt_min hγ₁.1 (by norm_num), fun γ hγ hγle p hp ↦ ?_⟩
  set A1 : ℝ := C * (1 / 4 : ℝ)⁻¹ * Real.sqrt γ
  set A2 : ℝ := Real.exp (-1 / (C * γ))
  refine ⟨2 ^ (p - 1) * ((IndependentSums.gammaMomentConst 2 * p ^ (2 : ℝ)⁻¹ * A1) ^ p +
    (IndependentSums.gammaMomentConst (1 / 2) * p ^ (1 / 2 : ℝ)⁻¹ * A2) ^ p), fun M hM hrot m x ↦ ?_⟩
  have hγ1 : γ ≤ γ₁ := hγle.trans (min_le_left _ _)
  have hγ32 : γ ≤ 1 / 32 := hγle.trans (min_le_right _ _)
  obtain ⟨⟨Y, Z, hYm, hZm, hdom, hY, hZ⟩, -⟩ := h γ M hM hrot hγ1 m (1 / 4)
    ⟨by linarith, by norm_num⟩ 1 (one_mem _) x
  have hA1 : 0 < A1 := by
    have := Real.sqrt_pos.2 hγ
    have : (0 : ℝ) < C := by linarith [hC]
    positivity
  have hA2 : 0 < A2 := Real.exp_pos _
  refine ⟨fun ω ↦ max (Y ω) 0 + max (Z ω) 0, (hYm.max measurable_const).add (hZm.max measurable_const),
    fun ω ↦ add_nonneg (le_max_right _ _) (le_max_right _ _),
    hdom.mono fun ω hω ↦ hω.trans (add_le_add (le_max_left _ _) (le_max_left _ _)), ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have m1 := ivcoarse_moment_pos hYm (by norm_num : (0 : ℝ) < 2) hA1 hp hY
  have m2 := ivcoarse_moment_pos hZm (by norm_num : (0 : ℝ) < 1 / 2) hA2 hp hZ
  have hf1 : Measurable fun ω ↦ ENNReal.ofReal (max (Y ω) 0) ^ p :=
    (ENNReal.measurable_ofReal.comp (hYm.max measurable_const)).pow_const p
  calc ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0 + max (Z ω) 0) ^ p ∂M.P.toMeasure
      ≤ ∫⁻ ω, 2 ^ (p - 1) * (ENNReal.ofReal (max (Y ω) 0) ^ p + ENNReal.ofReal (max (Z ω) 0) ^ p)
          ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = 2 ^ (p - 1) * (∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ^ p ∂M.P.toMeasure +
          ∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ^ p ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)),
          lintegral_add_left hf1]
    _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal ((IndependentSums.gammaMomentConst 2 * p ^ (2 : ℝ)⁻¹ * A1) ^ p) +
          ENNReal.ofReal ((IndependentSums.gammaMomentConst (1 / 2) * p ^ (1 / 2 : ℝ)⁻¹ * A2) ^ p)) :=
        mul_le_mul_right (add_le_add m1 m2) _
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg (mul_nonneg
          (IndependentSums.gammaMomentConst_pos (by norm_num)).le (Real.rpow_nonneg hp0.le _)) hA1.le) _)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg
          (IndependentSums.gammaMomentConst_pos (by norm_num)).le (Real.rpow_nonneg hp0.le _)) hA2.le) _),
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        have := ENNReal.ofReal_rpow_of_pos (x := 2) (p := p - 1) (by norm_num)
        rwa [ENNReal.ofReal_ofNat] at this
end IntermittentField
