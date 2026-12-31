module

public import AnomalousScaling.Model.Core.Model
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-!
# Effective diffusivity comparisons

The asymptotic in AZ (1.2) and the uniform scale comparisons in Lemma
`l.pre.homog`(a) follow from ABK26 Proposition 3.1.
-/

public section

open Algsuperdiff.Section3

namespace AnomalousScaling.Prelim

private theorem diffusivityRatios {γ cstar ν r : ℝ} (hγ : 0 < γ) (hcstar : 0 < cstar)
    (hr : r ≤ 1 / 3) (σ : ℤ → ℝ) (hσ : ∀ l, 0 < σ l)
    (happrox : ∀ l : ℤ,
      |σ l - Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)))| ≤
        r * σ l)
    (l' l : ℤ) (hl : l' ≤ l) :
    1 / 2 * σ l' ≤ σ l ∧
      σ l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * σ l' ∧
      (σ l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
        3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  let S (j : ℤ) := Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (j : ℝ)))
  have hb (j : ℤ) : 2 / 3 * σ j ≤ S j ∧ S j ≤ 4 / 3 * σ j := by
    have h := abs_le.mp ((happrox j).trans (mul_le_mul_of_nonneg_right hr (hσ j).le))
    change -(1 / 3 * σ j) ≤ σ j - S j ∧ σ j - S j ≤ 1 / 3 * σ j at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hbase : (0 : ℝ) < 3 := by norm_num
  have hlr : (l' : ℝ) ≤ l := by exact_mod_cast hl
  have hmono : S l' ≤ S l := by
    apply Real.sqrt_le_sqrt
    have he : 2 * γ * (l' : ℝ) ≤ 2 * γ * (l : ℝ) :=
      mul_le_mul_of_nonneg_left hlr (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he)
      (show 0 ≤ cstar * γ⁻¹ by positivity)) _
  let a := (3 : ℝ) ^ (γ * ((l : ℝ) - l'))
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
  have hapos : 0 ≤ a := zero_le_one.trans ha
  have hscaled : S l ≤ a * S l' := by
    have heq : (3 : ℝ) ^ (2 * γ * (l : ℝ)) =
        a ^ 2 * (3 : ℝ) ^ (2 * γ * (l' : ℝ)) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le, ← Real.rpow_add hbase]
      congr 1
      push_cast
      ring
    calc
      S l ≤ Real.sqrt (a ^ 2 * (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l' : ℝ)))) := by
        apply Real.sqrt_le_sqrt
        rw [heq, mul_add, show cstar * γ⁻¹ * (a ^ 2 * (3 : ℝ) ^ (2 * γ * (l' : ℝ))) =
          a ^ 2 * (cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l' : ℝ))) by ring]
        exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg ν) (one_le_pow₀ ha)) _
      _ = a * S l' := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hapos]
  have hscale := mul_le_mul_of_nonneg_left (hb l').2 hapos
  refine ⟨by linarith only [(hb l').1, hmono, (hb l).2],
    by nlinarith only [(hb l).1, hscaled, hscale], ?_⟩
  have hroot : Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤ S l := by
    calc
      _ = Real.sqrt (cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ cstar * γ⁻¹), Real.sqrt_mul hcstar.le,
          Real.sqrt_inv, Real.sqrt_eq_rpow ((3 : ℝ) ^ (2 * γ * (l : ℝ))),
          ← Real.rpow_mul hbase.le]
        congr 1
        ring_nf
      _ ≤ S l := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ν))
  have hsqrtγ := Real.sqrt_pos.2 hγ
  have hsqrtc := Real.sqrt_pos.2 hcstar
  have hkey : Real.sqrt cstar * (3 : ℝ) ^ (γ * (l : ℝ)) ≤ 4 / 3 * σ l * Real.sqrt γ := by
    have h := mul_le_mul_of_nonneg_right (hroot.trans (hb l).2) hsqrtγ.le
    rwa [show Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) *
      Real.sqrt γ = Real.sqrt cstar * (3 : ℝ) ^ (γ * (l : ℝ)) by field_simp] at h
  rw [Real.rpow_neg hcstar.le, ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
  apply (div_le_iff₀ (hσ l)).2
  calc
    (3 : ℝ) ^ (γ * (l : ℝ)) = (Real.sqrt cstar)⁻¹ *
        (Real.sqrt cstar * (3 : ℝ) ^ (γ * (l : ℝ))) := by field_simp
    _ ≤ (Real.sqrt cstar)⁻¹ * (4 / 3 * σ l * Real.sqrt γ) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = 4 / 3 * ((Real.sqrt cstar)⁻¹ * Real.sqrt γ * σ l) := by ring
    _ ≤ 3 / 2 * ((Real.sqrt cstar)⁻¹ * Real.sqrt γ * σ l) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by have := (hσ l).le; positivity)
    _ = 3 / 2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ * σ l := by ring

/-- AZ `e.intro.sigma` and `e.pre.ratio`, with the asymptotic constant chosen before
the shell normalization and the comparison threshold chosen before the model. -/
theorem effectiveDiffusivity_comparisons (d : ℕ) :
    ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ cstar : ℝ, 0 < cstar →
      ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
        ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
          (γ ≤ Cd⁻¹ ^ 10 * cstar ^ 10 → ∀ m : ℤ,
            |(Annealed.sigmaBar M m : ℝ) -
              Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)))| ≤
              Cd * cstar⁻¹ ^ 2 * Real.sqrt γ * |Real.log γ| * (Annealed.sigmaBar M m : ℝ)) ∧
          (γ ≤ γ₀ → ∀ l' l : ℤ, l' ≤ l →
            1 / 2 * (Annealed.sigmaBar M l' : ℝ) ≤ (Annealed.sigmaBar M l : ℝ) ∧
            (Annealed.sigmaBar M l : ℝ) ≤
              2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * (Annealed.sigmaBar M l' : ℝ) ∧
            (Annealed.sigmaBar M l : ℝ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
              3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) := by
  obtain ⟨C, hC, hABK⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let Cd := max 1 C
  have hCd : 1 ≤ Cd := le_max_left _ _
  have hCCd : C ≤ Cd := le_max_right _ _
  refine ⟨Cd, hCd, fun cstar hcstar ↦ ?_⟩
  obtain ⟨δ, hδ, hsmall⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := Cd * cstar⁻¹ ^ 2) (q := 1) (eps := 1 / 3) (by positivity) (by norm_num)
    (by norm_num)
  let gate := Cd⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp only [gate]; positivity
  refine ⟨min (1 / 4) (min gate δ), ⟨lt_min (by norm_num) (lt_min hgate hδ), min_le_left _ _⟩,
    fun γ M hM ↦ ?_⟩
  obtain ⟨hγ, hcs, _⟩ := hM
  have hγpos := hγ ▸ M.shellPrefix.gamma_pos
  have hbound (hg : γ ≤ gate) (m : ℤ) :
      |(Annealed.sigmaBar M m : ℝ) -
        Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)))| ≤
        Cd * cstar⁻¹ ^ 2 * Real.sqrt γ * |Real.log γ| * (Annealed.sigmaBar M m : ℝ) := by
    have hg' : M.gamma ≤ C⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
      rw [hγ, hcs]
      exact hg.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hC hCCd) _) (by positivity))
    have h := (hABK M hg').2 m
    rw [hγ, hcs] at h
    have hpos : 0 ≤ (Annealed.sigmaBar M m : ℝ) := (Annealed.sigmaBar M m).2.le
    exact h.trans (by gcongr)
  refine ⟨hbound, fun hg l' l hl ↦ ?_⟩
  have hmin := hg.trans (min_le_right _ _)
  have hr := hsmall γ hγpos (hmin.trans (min_le_right _ _))
  change Cd * cstar⁻¹ ^ 2 * (Real.sqrt γ * (|Real.log γ| ^ (1 : ℝ))) ≤ 1 / 3 at hr
  rw [Real.rpow_one, ← mul_assoc] at hr
  exact diffusivityRatios hγpos hcstar hr (fun j ↦ (Annealed.sigmaBar M j : ℝ))
    (fun j ↦ (Annealed.sigmaBar M j).2) (hbound (hmin.trans (min_le_left _ _))) l' l hl

end AnomalousScaling.Prelim
