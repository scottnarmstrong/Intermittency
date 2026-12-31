module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Count.CubeSplit
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Pullback.Response

/-! # The tail of the squared error of a cube, two scales below the cutoff

Source: `sections/14b-one.tex:405`. For the error `E_Q` of a cube `Q` of scale `l` at the cutoff
`l - 2`, `P[E_Q² > u] ≤ C exp(-(c/γ) u^{1/4})` for `u` at least a fixed level. The factor `1/γ` in the
exponent gives both the rate of (B3) and the tails of (B4). -/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The error at the matching cutoff exceeds `v`, for `v` at least a fixed level. -/
theorem exists_matching_tail (d : ℕ) [NeZero d] {cstar s v₀ : ℝ} (hcstar : 0 < cstar)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (x : Vec d) (m : ℤ) (v : ℝ), v₀ ≤ v →
        M.P.toMeasure {ω | v < homogErrorS s 1 x m (coeffField M.nu m ω) (sigmaBar M m)} ≤
          ENNReal.ofReal (2 * Real.exp (-(c / γ * Real.sqrt v))) := by
  obtain ⟨C, δ, hC, hδ, H⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set a := v₀ * s / (2 * C) with ha
  have ha0 : 0 < a := by positivity
  have hv2 : 0 < v₀ / 2 := by positivity
  refine ⟨min (a ^ 2) (Real.sqrt (1 / 2) / (2 * C)),
    min (min δ (s / 8)) (min (a ^ 2) (v₀ / (2 * C))), lt_min (by positivity) (by positivity),
    lt_min (lt_min hδ.1 (by positivity)) (lt_min (by positivity) (by positivity)),
    fun γ M hM hR hγ x m v hv ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγ1, hγ2⟩, hγ3, hγ4⟩ := hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hv0 : 0 < v := hv₀.trans_le hv
  obtain ⟨Y, Z, -, -, hdom, hY, hZ⟩ := (H γ M hM hR hγ1 m s ⟨by linarith, hs1⟩ 1 (one_mem _) x).1
  set A := C * s⁻¹ * Real.sqrt γ with hA
  set B := Real.exp (-1 / (C * γ)) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := Real.exp_pos _
  -- the scales are below the level
  have hAv : A ≤ v₀ / 2 := by
    have h1 : Real.sqrt γ ≤ a := Real.sqrt_le_iff.2 ⟨ha0.le, hγ3⟩
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [ha]; field_simp
  have hBv : B ≤ v₀ / 2 := by
    have h1 : 1 / (C * γ) ≤ Real.exp (1 / (C * γ)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [hB, neg_div, Real.exp_neg]
    refine (inv_anti₀ (by positivity) h1).trans ?_
    rw [one_div, inv_inv]
    refine (mul_le_mul_of_nonneg_left hγ4 hC0.le).trans_eq ?_
    field_simp
  have htail {σ : ℝ} {X : (ℤ → ShellField d) → ℝ} {D : ℝ} (hD : 0 < D) (hDv : D ≤ v₀ / 2)
      (hX : IsBigOWith M.P.toMeasure (gammaSigma σ) X D) :
      M.P.toMeasure {ω | v / 2 < X ω} ≤ ENNReal.ofReal (Real.exp (-((v / 2 / D) ^ σ))) := by
    have h := hX (t := v / 2 / D) ((one_le_div hD).2 (hDv.trans (by linarith)))
    rw [mul_div_cancel₀ _ hD.ne', gammaSigma_apply, ← Real.exp_neg] at h
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  have hroot : Real.sqrt v * v₀ ≤ v := by
    nlinarith [Real.sq_sqrt hv0.le, Real.sqrt_nonneg v, Real.le_sqrt_of_sq_le
      (show v₀ ^ 2 ≤ v by nlinarith)]
  have h1 : M.P.toMeasure {ω | v / 2 < Y ω} ≤ ENNReal.ofReal (Real.exp
      (-(min (a ^ 2) (Real.sqrt (1 / 2) / (2 * C)) / γ * Real.sqrt v))) := by
    refine (htail hA0 hAv hY).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    rw [Real.rpow_two]
    have h2 : (v / 2 / A) ^ 2 = v ^ 2 * a ^ 2 / v₀ ^ 2 / γ := by
      rw [hA, ha, div_pow, mul_pow, Real.sq_sqrt hγ0.le]
      field_simp
    rw [h2]
    calc _ ≤ a ^ 2 / γ * Real.sqrt v := by gcongr; exact min_le_left _ _
      _ = (Real.sqrt v * v₀ * v₀) * a ^ 2 / v₀ ^ 2 / γ := by field_simp
      _ ≤ v ^ 2 * a ^ 2 / v₀ ^ 2 / γ := by
        gcongr
        nlinarith
  have h3 : M.P.toMeasure {ω | v / 2 < Z ω} ≤ ENNReal.ofReal (Real.exp
      (-(min (a ^ 2) (Real.sqrt (1 / 2) / (2 * C)) / γ * Real.sqrt v))) := by
    refine (htail hB0 hBv hZ).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    have h2 : (v / 2 / B) ^ (1 / 2 : ℝ) =
        Real.sqrt v * Real.sqrt (1 / 2) * Real.exp (1 / (2 * C * γ)) := by
      rw [hB, neg_div, Real.exp_neg, div_inv_eq_mul, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
        ← Real.exp_half, div_eq_mul_one_div v, Real.sqrt_mul hv0.le]
      congr 2
      field_simp
    have h4 : 1 / (2 * C * γ) ≤ Real.exp (1 / (2 * C * γ)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [h2]
    calc _ ≤ Real.sqrt (1 / 2) / (2 * C) / γ * Real.sqrt v := by gcongr; exact min_le_right _ _
      _ = Real.sqrt v * Real.sqrt (1 / 2) * (1 / (2 * C * γ)) := by field_simp
      _ ≤ _ := by gcongr
  refine (measure_mono_ae (t := {ω | v / 2 < Y ω} ∪ {ω | v / 2 < Z ω}) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · filter_upwards [hdom] with ω hω hlt
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    have h5 : v < Y ω + Z ω := lt_of_lt_of_le hlt hω
    linarith [hn.1, hn.2]
  · rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add h1 h3

/-- **The tail of `E_Q²`**: `P[E_Q² > u] ≤ C exp(-(c/γ) u^{1/4})` for `u ≥ u₀`. -/
theorem exists_errorSq_tail (d : ℕ) [NeZero d] {cstar s u₀ : ℝ} (hcstar : 0 < cstar)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hu₀ : 0 < u₀) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (x : Vec d) (l : ℤ) (u : ℝ), u₀ ≤ u →
        M.P.toMeasure {ω | u < homogErrorS s 1 x l (coeffField M.nu (l - 2) ω)
            (sigmaBar M (l - 2)) ^ 2} ≤
          ENNReal.ofReal (2 * 9 ^ d * Real.exp (-(c / γ * u ^ (1 / 4 : ℝ)))) := by
  classical
  set D : ℝ := 2 * 9 ^ d with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨c, γ₀, hc, hγ₀, H⟩ := exists_matching_tail d (v₀ := min 1 (Real.sqrt (u₀ / D))) hcstar
    hs0 hs1 (lt_min one_pos (by positivity)) (min_le_left _ _)
  refine ⟨c * D⁻¹ ^ (1 / 4 : ℝ), min γ₀ (s / 8), by positivity, lt_min hγ₀ (by positivity),
    fun γ M hM hR hγ x l u hu ↦ ?_⟩
  have hu0 : 0 < u := hu₀.trans_le hu
  have hσ : 0 < sigmaBar M (l - 2) := (Annealed.sigmaBar M (l - 2)).2
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  let F := descendantsAtScale (originCube d l) (l - 2)
  let e (P : TriadicCube d) (ω : ℤ → ShellField d) := homogErrorS s 1 (x + triadicCubeShift P) (l - 2)
    (coeffField M.nu (l - 2) ω) (sigmaBar M (l - 2))
  have hcard : F.card = 9 ^ d := by
    have h : l - 2 ≤ (originCube d l).scale := by change l - 2 ≤ l; lia
    rw [show F = descendantsAtScale (originCube d l) (l - 2) from rfl,
      descendantsAtScale_eq_descendantsAtDepth _ h, descendantsAtDepth_card]
    change ((3 : ℕ) ^ d) ^ (l - (l - 2)).toNat = _
    rw [show (l - (l - 2)).toNat = 2 by lia, ← pow_mul, mul_comm d 2, pow_mul]
    norm_num
  have hsub : {ω | u < homogErrorS s 1 x l (coeffField M.nu (l - 2) ω) (sigmaBar M (l - 2)) ^ 2} ⊆
      ⋃ P ∈ F, {ω | Real.sqrt (u / D) < e P ω} := by
    intro ω (hω : u < _)
    by_contra! hn
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hn
    have h := pre_count_cube_error_sq_le_two_generations hI
      (coeffField_isUniformlyElliptic M.nu_pos (l - 2) ω (rotCube_isDomain hI x l).2.1) hs0 hσ
    refine (hω.trans_le h).not_ge ?_
    have h2 : ∑ P ∈ F, e P ω ^ 2 ≤ F.card • (u / D) := Finset.sum_le_card_nsmul _ _ _ fun P hP ↦
      (pow_le_pow_left₀ (homogErrorS_nonneg hs0 _ _ _ _ _) (hn P hP) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    rw [hcard, nsmul_eq_mul] at h2
    refine (mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq ?_
    push_cast
    rw [hD]; field_simp
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun P _ ↦ H γ M hM hR (hγ.trans (min_le_left _ _)) _ _ _
    ((min_le_right _ _).trans (Real.sqrt_le_sqrt (by gcongr)))).trans (le_of_eq ?_)
  rw [hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h3 : Real.sqrt (Real.sqrt (u / D)) = D⁻¹ ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hu0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), div_eq_inv_mul]
    norm_num
  rw [h3]
  push_cast
  congr 1
  rw [hD]
  ring_nf

end ScalarMultifractal.One.Diff.Core
