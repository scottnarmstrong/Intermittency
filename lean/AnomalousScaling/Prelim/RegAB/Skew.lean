module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Perturb.SmoothSmall

/-!
# Smooth skew perturbations on paths

The scaled skew size on a subcube and the centered error bound from
AZ sections/05-preliminaries.tex:345–347.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

theorem regSkewSize_le_of_subset {K : Vec d → Mat d} {U W : Set (Vec d)}
    {j m : ℤ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hU : U ⊆ W) (hjm : j ≤ m) :
    skewSize σ j U K ≤ ENNReal.ofReal (τ / σ * (3 : ℝ) ^ (j - m)) * skewSize τ m W K := by
  let r : ℝ := (3 : ℝ) ^ (j - m)
  have hr : r ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h₁ : (3 : ℝ) ^ j = r * (3 : ℝ) ^ m := by
    rw [show r = (3 : ℝ) ^ (j - m) from rfl, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      sub_add_cancel]
  have h₂ : (3 : ℝ) ^ (2 * j) ≤ r * (3 : ℝ) ^ (2 * m) := by
    calc
      _ = r ^ 2 * (3 : ℝ) ^ (2 * m) := by
        rw [mul_comm 2 j, mul_comm 2 m, zpow_mul, zpow_mul, h₁, zpow_ofNat, zpow_ofNat, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_left (by positivity : 0 ≤ r) hr)
        (by positivity)
  have hscale : τ / σ * r * τ⁻¹ = σ⁻¹ * r := by field_simp
  rw [skewSize, skewSize, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hscale,
    ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
    mul_assoc (ENNReal.ofReal σ⁻¹) (ENNReal.ofReal r), mul_add (ENNReal.ofReal r)]
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← h₁]
    exact mul_le_mul' le_rfl (essSup_mono_measure' (Measure.restrict_mono hU le_rfl))
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h₂)
      (essSup_mono_measure' (Measure.restrict_mono hU le_rfl))

/-- A skew perturbation controlled at scale `m` raises the centered error at
a smaller scale by at most the additive budget in AZ (05:345). -/
theorem exists_regularity_centeredError_add_skew (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ {x : Vec d} {j m : ℤ} {W : Set (Vec d)},
        rotCube R x j ⊆ W → j ≤ m →
      ∀ {a : CoeffField d}, IsUniformlyElliptic (rotCube R x j) a →
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty W K →
      ∀ {σ τ t₀ γ : ℝ}, 0 < σ → 0 < τ → γ ≤ 1 →
        τ ≤ 2 * (3 : ℝ) ^ (γ * ((m : ℝ) - j)) * σ →
        0 ≤ t₀ → t₀ ≤ C⁻¹ → skewSize τ m W K ≤ ENNReal.ofReal t₀ →
        homogErrorS (1 / 32) R x j a σ ≤ 1 →
        homogErrorS (1 / 32) R x j
          (fun y ↦ a y + (K y - volumeAverageMat (rotCube R x j) K)) σ ≤
          Real.sqrt 3 * homogErrorS (1 / 32) R x j a σ + C * t₀ := by
  obtain ⟨A, hA, hperturb⟩ := homogErrorS_add_smooth_skew_sq_le (d := d) hd
  refine ⟨2 * A, by linarith, ?_⟩
  intro R hR x j m W hsub hjm a ha K hK σ τ t₀ γ hσ hτ hγ hratio ht₀ ht₀' hsize he
  let U := rotCube R x j
  have hKU : IsSkewW2Infty U K := by
    obtain ⟨hsk, hdiff, L, hL⟩ := hK
    exact ⟨fun y hy ↦ hsk y (hsub hy), fun y hy ↦ hdiff y (hsub hy), L, hL.mono hsub⟩
  have hratio' : τ / σ * (3 : ℝ) ^ (j - m) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ).2 hratio) (zpow_nonneg three_pos.le (j - m))
    refine h.trans ?_
    rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add three_pos]
    have hdiff : 0 ≤ ((m : ℝ) - j) := sub_nonneg.2 (by exact_mod_cast hjm)
    have hpow : γ * ((m : ℝ) - j) + ((j - m : ℤ) : ℝ) ≤ 0 := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hγ hdiff]
    exact mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hpow)
  have hB := (regSkewSize_le_of_subset hσ hτ hsub hjm).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hratio') hsize)
  rw [← ENNReal.ofReal_mul (by norm_num)] at hB
  have hB' : (skewSize σ j U K).toReal ≤ 2 * t₀ := ENNReal.toReal_le_of_le_ofReal (by positivity) hB
  have hsmall : (skewSize σ j U K).toReal ≤ A⁻¹ := by
    refine hB'.trans ((mul_le_mul_of_nonneg_left ht₀' (by norm_num)).trans_eq ?_)
    field_simp
  have hU := rotCube_isDomain hR x j
  have hUpos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU.1.measure_pos volume hU.2.2).ne'
      hU.2.1.measure_lt_top.ne
  have hs := hperturb hR hU.1.measurableSet hUpos subset_rfl ha hKU hσ
    (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num) (by norm_num : (0 : ℝ) < 1)
    le_rfl he hsmall
  let B := (skewSize σ j U K).toReal
  let E := homogErrorS (1 / 32) R x j a σ
  have hAB : A * B ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < A)).1 (by simpa only [one_div] using hsmall)
  have hsq : A * B ^ 2 ≤ ((2 * A) * t₀) ^ 2 := by
    have hBB : B ^ 2 ≤ (2 * t₀) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hB' _
    have hAA : A ≤ A ^ 2 := le_self_pow₀ hA (by decide : 2 ≠ 0)
    calc
      _ ≤ A ^ 2 * (2 * t₀) ^ 2 := mul_le_mul hAA hBB (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hmain : (1 + 1 + A * B) * E ^ 2 + A * (1 : ℝ)⁻¹ * B ^ 2 ≤
      (Real.sqrt 3 * E + 2 * A * t₀) ^ 2 := by
    rw [inv_one, mul_one]
    have hleft := mul_le_mul_of_nonneg_right (show 1 + 1 + A * B ≤ 3 by linarith only [hAB])
      (sq_nonneg E)
    have hright : 3 * E ^ 2 = (Real.sqrt 3 * E) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hright] at hleft
    nlinarith only [hleft, hsq, mul_nonneg (show 0 ≤ Real.sqrt 3 * E by positivity)
      (show 0 ≤ 2 * A * t₀ by positivity)]
  exact le_of_sq_le_sq (hs.trans hmain) (by positivity)

end AnomalousScaling.Prelim
