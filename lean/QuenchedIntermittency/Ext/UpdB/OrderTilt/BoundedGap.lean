module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import IntermittentField.Exponents.Conventions.Step.Mono
import Mathlib.Analysis.Convex.Deriv
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation
import QuenchedIntermittency.Ext.UpdB.Strain.Moments
import QuenchedIntermittency.Ext.UpdB.Strain.Profile

/-! # The constants of the tilt, and bounded depths

Section 11, Step 6a. On `[Λ₀, Λ₁]` the logarithmic moment generating function `Λ = Υ log 3` of the
strain and its derivative lie between positive constants which do not depend on the law. The
structure function is nondecreasing in the depth, which gives the lower profile for bounded gaps.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.SubGaussian IntermittentField
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTilt

/-- Step 6a, the constants. With `C` depending only on `d` and `c*`, and with
`l₀ = log (1 + log 3/(2(d+2)) Λ₀²)`: on `[Λ₀, Λ₁]` the function `Λ = Υ log 3` satisfies
`l₀ ≤ Λ ≤ C K²`, `l₀/Λ₁ ≤ Λ' ≤ C Λ₁`, `K Λ' ≤ (C Λ₁²/l₀) Λ` and `Υ ≤ C Λ₁²/log 3`. -/
theorem exists_profile_constants (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ)
      (Λ₀ Λ₁ : ℝ), 0 < Λ₀ → ∀ K ∈ Set.Icc Λ₀ Λ₁,
      let L := fun K ↦ Real.log 3 * strainProfile cstar ρ hρ K
      let l₀ := Real.log (1 + Real.log 3 / (2 * (d + 2)) * Λ₀ ^ 2)
      0 < l₀ ∧ l₀ ≤ L K ∧ L K ≤ C * K ^ 2 ∧ l₀ / Λ₁ ≤ deriv L K ∧ deriv L K ≤ C * Λ₁ ∧
        K * deriv L K ≤ C * Λ₁ ^ 2 / l₀ * L K ∧
        strainProfile cstar ρ hρ K ≤ C * Λ₁ ^ 2 / Real.log 3 := by
  obtain ⟨b, hb, hpsi⟩ := exists_psi2Norm_truncatedStrain_le d cstar hcstar
  refine ⟨4 * b ^ 2, by positivity, fun ρ hρ Λ₀ Λ₁ hΛ₀ K hK ↦ ?_⟩
  intro L l₀
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := hΛ₀.trans_le hK.1
  have hΛ₁ : 0 < Λ₁ := hK0.trans_le hK.2
  obtain ⟨h0, -, -, hsmooth, hconv, hlow⟩ := strainProfile_analytic_properties cstar ρ hρ
  have hL0 : L 0 = 0 := by simp only [L, h0, mul_zero]
  have hupper (t : ℝ) : L t ≤ b ^ 2 * t ^ 2 := by
    obtain ⟨M, hM, -, rfl⟩ := hρ.2
    have hX := measurable_axialStrain (d := d) cstar hcstar
    have hs : IdentDistrib (axialStrain (d := d) cstar hcstar)
        (fun j ↦ -axialStrain cstar hcstar j) (ShellField.zeroShellLaw M.P).toMeasure
        (ShellField.zeroShellLaw M.P).toMeasure :=
      ⟨hX.aemeasurable, hX.neg.aemeasurable, map_axialStrain_neg M M.gamma cstar hcstar hM⟩
    refine le_of_eq_of_le ?_ (cgf_le_sq_mul_sq hs hb (hpsi M M.gamma hM).1 t)
    simp only [L, strainProfile, Real.logb]
    rw [mul_div_cancel₀ _ hlog.ne']
    rfl
  have hl₀ : 0 < l₀ := Real.log_pos (by
    have : 0 < Real.log 3 / (2 * ((d : ℝ) + 2)) * Λ₀ ^ 2 := by positivity
    linarith only [this])
  have hlower : l₀ ≤ L K := by
    have h1 := mul_le_mul_of_nonneg_left (hlow K) hlog.le
    rw [Real.logb, mul_div_cancel₀ _ hlog.ne'] at h1
    refine le_trans (Real.log_le_log (by positivity) ?_) h1
    have := pow_le_pow_left₀ hΛ₀.le hK.1 2
    gcongr
  have hLconv : ConvexOn ℝ Set.univ L := hconv.convexOn.smul hlog.le
  have hdiff : DifferentiableAt ℝ L K :=
    ((hsmooth.differentiable (by simp)) K).const_mul _
  have hd1 : l₀ / Λ₁ ≤ deriv L K := by
    have h1 := hLconv.slope_le_deriv (Set.mem_univ 0) (Set.mem_univ K) hK0 hdiff
    rw [slope_def_field, hL0, sub_zero, sub_zero] at h1
    exact (div_le_div₀ (hl₀.le.trans hlower) hlower hK0 hK.2).trans h1
  have hd2 : deriv L K ≤ 4 * b ^ 2 * K := by
    have h1 := hLconv.deriv_le_slope (Set.mem_univ K) (Set.mem_univ (2 * K))
      (by linarith only [hK0]) hdiff
    rw [slope_def_field] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith only [hK0])]
    have h2 := hupper (2 * K)
    linarith only [h2, hl₀, hlower]
  have hd3 : 4 * b ^ 2 * K ≤ 4 * b ^ 2 * Λ₁ := mul_le_mul_of_nonneg_left hK.2 (by positivity)
  have hK2 : K ^ 2 ≤ Λ₁ ^ 2 := pow_le_pow_left₀ hK0.le hK.2 2
  have hU : L K ≤ 4 * b ^ 2 * K ^ 2 := by
    have : 0 ≤ b ^ 2 * K ^ 2 := by positivity
    linarith only [hupper K, this]
  refine ⟨hl₀, hlower, hU, hd1, hd2.trans hd3, ?_, ?_⟩
  · have h1 : K * deriv L K ≤ 4 * b ^ 2 * Λ₁ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hd2 hK0.le
      have h3 := mul_le_mul_of_nonneg_left hK2 (show 0 ≤ 4 * b ^ 2 by positivity)
      linarith only [h2, h3]
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hl₀]
    exact mul_le_mul_of_nonneg_left hlower (by positivity)
  · rw [le_div_iff₀ hlog, mul_comm]
    exact hU.trans (mul_le_mul_of_nonneg_left hK2 (by positivity))

/-- Step 6a, bounded depths. The structure function `𝒮⁰_p` is nondecreasing in the depth. If the gap
`s` is at most `S₁`, if `0 ≤ U` and `a ≤ U`, and if `c ≤ 3^{-U S₁/2}`, then
`c^p 3^{a s} ≤ 1` for `p ≥ 2`, and `c^p 3^{a s} 𝒮⁰_p(N - s) ≤ 𝒮⁰_p(N)`. -/
theorem exists_boundedGap (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (N s : ℤ) (_hs : 0 ≤ s) (_hN : s + 2 ≤ N),
        inviscidStructureFn M e' p (N - s) (by omega) ≤
          inviscidStructureFn M e' p N (by omega) ∧
        ∀ c a U S₁ : ℝ, 0 < c → 0 ≤ U → a ≤ U → s ≤ S₁ → c ≤ (3 : ℝ) ^ (-(U * S₁ / 2)) →
          c ^ p * (3 : ℝ) ^ (a * s) ≤ 1 ∧
          ENNReal.ofReal (c ^ p * (3 : ℝ) ^ (a * s)) *
              inviscidStructureFn M e' p (N - s) (by omega) ≤
            inviscidStructureFn M e' p N (by omega) := by
  obtain ⟨γA, hγA, hmono⟩ := exconv_inviscidStructureFn_mono_of_one_le d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hRot e' he p hp N s hs hN ↦ ?_⟩
  have hstep := hmono γ hγ hle M hM hRot e' he p (one_le_two.trans hp)
  have hgap : ∀ (n : ℕ) (m : ℤ) (hm : 2 ≤ m), inviscidStructureFn M e' p m hm ≤
      inviscidStructureFn M e' p (m + n) (by omega) := by
    intro n
    induction n with
    | zero => intro m hm; simp only [Nat.cast_zero, add_zero, le_refl]
    | succ n ih =>
      intro m hm
      refine (ih m hm).trans ((hstep (m + n) (by omega)).trans_eq ?_)
      congr 1
      push_cast
      ring
  have hNs : inviscidStructureFn M e' p (N - s) (by omega) ≤
      inviscidStructureFn M e' p N (by omega) := by
    refine (hgap s.toNat (N - s) (by omega)).trans_eq ?_
    congr 1
    omega
  refine ⟨hNs, fun c a U S₁ hc hU ha hS hcU ↦ ?_⟩
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : c ^ p * (3 : ℝ) ^ (a * s) ≤ 1 := by
    have h2 : c ^ p ≤ (3 : ℝ) ^ (-(U * S₁ / 2) * p) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow hc.le hcU (by linarith only [hp])
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    have h3 : 0 ≤ U * S₁ := mul_nonneg hU (hs'.trans hS)
    have h4 := mul_le_mul_of_nonneg_left hp h3
    have h5 := mul_le_mul_of_nonneg_right ha hs'
    have h6 := mul_le_mul_of_nonneg_left hS hU
    linarith only [h4, h5, h6]
  refine ⟨h1, le_trans ?_ hNs⟩
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 h1)

end QuenchedIntermittency.OrderTilt
