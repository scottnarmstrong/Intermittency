module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le
import IntermittentField.Exponents.Conventions.Real

/-!
# The relative amplitude of a shell

(e.bsD.eta) of *Quenched intermittency* (`sections/13-bshells.tex`, Step D6, lines 257–260):
`3^{γ j} / σ̄_i` is within one percent of `c⋆^{-1/2} √γ` when `|j - i| ≤ 3L + 5` and the molecular
ratio at the scale `n + 2` is small. The case `(i, j) = (r - 3L - 3, r)` is the amplitude `η_r`; the
other cases compare the diffusivities of the scales in one descent step.
-/

public section

open Algsuperdiff.Section3 AnomalousScaling IntermittentField

namespace QuenchedIntermittency.QuadrupoleGrowth

private theorem three_rpow_near {x : ℝ} (hx : |x| ≤ 1 / 1000) :
    99 / 100 + 7 / 1000 ≤ (3 : ℝ) ^ x ∧ (3 : ℝ) ^ x ≤ 1 + 3 / 1000 := by
  have hl : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hl0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hy : |Real.log 3 * x| ≤ 1 / 500 := by
    rw [abs_mul, abs_of_nonneg hl0]
    calc _ ≤ 2 * (1 / 1000 : ℝ) := mul_le_mul hl hx (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [Real.rpow_def_of_pos three_pos]
  have h := Real.abs_exp_sub_one_le (x := Real.log 3 * x) (hy.trans (by norm_num))
  constructor
  · linarith only [Real.add_one_le_exp (Real.log 3 * x), (abs_le.1 hy).1]
  · have hq : Real.exp (Real.log 3 * x) ≤ 1 / (1 - 1 / 500) := by
      have h3 := Real.add_one_le_exp (-(Real.log 3 * x))
      have h4 : 1 - 1 / 500 ≤ Real.exp (-(Real.log 3 * x)) := by linarith only [h3, (abs_le.1 hy).2]
      rw [Real.exp_neg] at h4
      rw [le_div_iff₀ (by norm_num)]
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (Real.log 3 * x)).le
      rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h5
    exact hq.trans (by norm_num)

/-- **(e.bsD.eta)**, for all pairs of scales at distance at most `3L + 5`. -/
theorem exists_amplitude_near (d : ℕ) (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ) (Cmol : ℝ) (hCmol : 0 ≤ Cmol) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (L : ℕ), γ * (3 * L + 10) ≤ 1 / 1000 →
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ∀ i j : ℤ, n - 3 * L - 3 ≤ i → |j - i| ≤ 3 * L + 5 →
        |(3 : ℝ) ^ (γ * (j : ℝ)) / sigmaBar M i - (Real.sqrt cstar)⁻¹ * Real.sqrt γ| ≤
          1 / 100 * ((Real.sqrt cstar)⁻¹ * Real.sqrt γ) := by
  obtain ⟨γ₁, C, hγ₁, happrox⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hsmall⟩ := exconv_small_sqrt_mul_log (1000 * C)
  obtain ⟨γ₃, hγ₃, _, hblock⟩ := exconv_blockLength_threshold hκ (1 + 2000 * Cmol) (c := 1) one_pos
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro γ M hγ hγ₀ hM hR n L hγL hmol i j hi hij
  simp only [le_min_iff] at hγ₀
  have hsc := Real.sqrt_pos.2 hcstar.1
  have hsγ := Real.sqrt_pos.2 hγ
  have hσ : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  set σ : ℝ := sigmaBar M i with hσdef
  set P : ℝ := Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (i : ℝ)) with hPdef
  have hP : 0 < P := by positivity
  have hPsq : P ^ 2 = cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (i : ℝ)) := by
    rw [hPdef, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hcstar.1.le, Real.sq_sqrt hγ.le,
      ← Real.rpow_natCast ((3 : ℝ) ^ (γ * (i : ℝ))), ← Real.rpow_mul three_pos.le]
    congr 2
    push_cast
    ring
  have hreal (x y : ℤ) (hxy : |x - y| ≤ 3 * L + 5) : |γ * ((x : ℝ) - y)| ≤ 1 / 1000 := by
    have h : |((x : ℝ) - y)| ≤ 3 * L + 5 := by exact_mod_cast hxy
    rw [abs_mul, abs_of_pos hγ]
    refine (mul_le_mul_of_nonneg_left h hγ.le).trans (le_trans ?_ hγL)
    exact mul_le_mul_of_nonneg_left (by linarith only []) hγ.le
  -- the molecular ratio at the scale `i`
  have hν : M.nu ^ 2 ≤ P ^ 2 / 1000 := by
    have hh := (hblock γ hγ hγ₀.2.2).1
    have hh0 : 0 < (blockLength κ γ : ℝ) := by linarith only [hh, hCmol]
    have h1 : molecularRatio M.nu γ cstar (n + 2) ≤ 1 / 2000 :=
      hmol.trans ((div_le_iff₀ hh0).2 (by linarith only [hh]))
    have h2 : (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) ≤ 2 * (3 : ℝ) ^ (2 * γ * (i : ℝ)) := by
      by_cases hni : n + 2 ≤ i
      · have h3 : (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (2 * γ * (i : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hni) (by positivity))
        linarith only [h3, Real.rpow_nonneg three_pos.le (2 * γ * (i : ℝ))]
      · have h3 := (three_rpow_near (hreal (n + 2) i (abs_le.2 ⟨by omega, by omega⟩))).2
        have h4 : (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) =
            ((3 : ℝ) ^ (γ * (((n + 2 : ℤ) : ℝ) - i))) ^ 2 * (3 : ℝ) ^ (2 * γ * (i : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
          congr 1
          push_cast
          ring
        rw [h4]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (pow_le_pow_left₀ (by positivity) h3 2).trans (by norm_num)
    unfold molecularRatio at h1
    rw [div_le_iff₀ (by have := hcstar.1; positivity)] at h1
    have h5 : M.nu ^ 2 * γ ≤ cstar * (3 : ℝ) ^ (2 * γ * (i : ℝ)) / 1000 := by
      have := mul_le_mul_of_nonneg_left h2 hcstar.1.le
      linarith only [h1, this]
    rw [hPsq]
    calc M.nu ^ 2 = M.nu ^ 2 * γ * γ⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hγ.ne', mul_one]
      _ ≤ cstar * (3 : ℝ) ^ (2 * γ * (i : ℝ)) / 1000 * γ⁻¹ :=
        mul_le_mul_of_nonneg_right h5 (inv_pos.2 hγ).le
      _ = _ := by ring
  have hS : profile M.nu γ cstar i = Real.sqrt (M.nu ^ 2 + P ^ 2) := by rw [profile, hPsq]
  have hSl : P ≤ profile M.nu γ cstar i := by
    rw [hS]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hSu : profile M.nu γ cstar i ≤ (1 + 1 / 1000) * P := by
    rw [hS, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hν, sq_nonneg P]⟩
  have hclose := happrox γ hγ hγ₀.1 M hM hR i
  have hlog : C * Real.sqrt γ * |Real.log γ| ≤ 1 / 3000 := by
    have := hsmall γ hγ hγ₀.2.1
    linarith only [this]
  obtain ⟨hc1, hc2⟩ := abs_le.1 (hclose.trans (mul_le_mul_of_nonneg_right hlog hσ.le))
  rw [← hσdef] at hc1 hc2
  -- the ratio of the amplitude and its reference value
  obtain ⟨ht1, ht2⟩ := three_rpow_near (hreal j i hij)
  set t : ℝ := (3 : ℝ) ^ (γ * ((j : ℝ) - i)) with ht
  set c : ℝ := (Real.sqrt cstar)⁻¹ * Real.sqrt γ with hc
  have hc0 : 0 < c := by positivity
  have hkey : (3 : ℝ) ^ (γ * (j : ℝ)) = c * (t * P) := by
    have : (3 : ℝ) ^ (γ * (j : ℝ)) = t * (3 : ℝ) ^ (γ * (i : ℝ)) := by
      rw [ht, ← Real.rpow_add three_pos]
      congr 1
      ring
    rw [this, hc, hPdef]
    field_simp
  have h1 : t * P ≤ (1 + 1 / 100) * σ := by
    have := mul_le_mul ht2 (hSl.trans (by linarith only [hc1] :
      profile M.nu γ cstar i ≤ (1 + 1 / 3000) * σ)) hP.le (by norm_num)
    linarith only [this, hσ]
  have h2 : (1 - 1 / 100) * σ ≤ t * P := by
    have h3 : (1 - 1 / 3000) * σ ≤ (1 + 1 / 1000) * P := by linarith only [hc2, hSu]
    have h4 := mul_le_mul_of_nonneg_right ht1 hP.le
    linarith only [h3, h4, hσ]
  rw [hkey, abs_le]
  constructor
  · have := (le_div_iff₀ hσ).2 h2
    have h5 := mul_le_mul_of_nonneg_left this hc0.le
    rw [← mul_div_assoc] at h5
    linarith only [h5]
  · have := (div_le_iff₀ hσ).2 h1
    have h5 := mul_le_mul_of_nonneg_left this hc0.le
    rw [← mul_div_assoc] at h5
    linarith only [h5]

end QuenchedIntermittency.QuadrupoleGrowth
