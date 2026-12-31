module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Prelim.CountGeo.Paths
import ScalarMultifractal.Growth.Directions.Inviscid
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Oscillation.Depth.Iteration
import ScalarMultifractal.Oscillation.Recursion.Main

/-!
# The oscillation bound near a compact set

Proposition 6.5(a) (`sections/06-pressure.tex:97-100`, Step 4 of the proof at `:126`). The recursion is iterated on a
compact neighbourhood of `K`. The bound of `V(m, K)^p` by `C (N+3)^C 𝒮⁰_p(N)` holds for all `m ≤ N`, `N ≥ 2`
(`exists_oscMoment_le`): at the depths below the threshold of the recursion the maximum principle and `𝒮⁰_p ≥ (3/4)^p`
give it. `exists_sum_osc_le` is the bound in the form of clause (a) of `oscillations_increments`, for all orders
`p ∈ [1, P]`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Recursion

/-- **Proposition 6.5(a), with two depths.** For compact `K ⊆ D`, `∑_{I ∩ K ≠ ∅} |I| 𝔼 (3^m osc_I u_ξ)^p ≤ C (N+3)^C 𝒮⁰_p(N)`,
the sum over the cells of scale `-m`, for all `m ≤ N`, `N ≥ 2`, uniformly in the law, the unit slope and `p ∈ [1, P]`. -/
theorem exists_oscMoment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ p ∈ Set.Icc 1 P, ∀ e' : Vec d, vecNorm e' = 1 → ∀ m N : ℕ, m ≤ N → ∀ hN : 2 ≤ (N : ℤ),
      oscMoment M ξ p m K ≤ ENNReal.ofReal (C * ((N : ℝ) + 3) ^ C) * inviscidStructureFn M e' p N hN := by
  obtain ⟨jd, HR⟩ := exists_recursion d hd cstar hcstar (5 / 6) (by norm_num)
  obtain ⟨γ₁, hγ₁, HR⟩ := HR P hP
  obtain ⟨γ₂, hγ₂, HC⟩ := exists_oscMoment_crude d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, HG⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle K hK hKD ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open (cube_isDomain (0 : Vec d) 0).1 hKD
  obtain ⟨a, C, ha, hC, m₀, hm₀, HR⟩ := HR γ hγ hle.1 _ hK.cthickening hδK
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (3 / 2) by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)
  set m₁ : ℕ := max m₀ r with hm₁
  have hrad : 3 / 2 * 1 * (3 : ℝ) ^ (-(m₁ : ℤ)) ≤ δ := by
    have h1 : (3 : ℝ) ^ (-(m₁ : ℤ)) ≤ (3 : ℝ)⁻¹ ^ r := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    have h2 := (lt_div_iff₀' (by norm_num)).1 hr
    linarith only [h1, h2]
  set h : ℕ := (blockLength (5 / 6) γ).toNat
  obtain ⟨M₀, hM₀⟩ := Depth.exists_lastDepth_le h jd m₁
  obtain ⟨CK, hCK, HI⟩ := Depth.exists_rpow_le_of_recursion (E := Vec d) (P₁ := P) ha hC (Real.sqrt_nonneg (d : ℝ))
    zero_le_one (fun m (hm : m₁ ≤ m) ↦ (by have := (le_max_left m₀ r).trans hm; omega :
      m - (h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉₊ + jd + 6) < m)) hM₀
  set D : ℝ := (max 1 √d * 3 ^ m₁) ^ P * (4 / 3) ^ P with hD
  have hb1 : 1 ≤ max 1 √d * (3 : ℝ) ^ m₁ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))
  refine ⟨CK + D, by positivity, fun M hM hrot ξ hξ p hp e' he' m N hmN hN ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  obtain ⟨hmono, hlow⟩ := HG γ hγ hle.2.2 M hM hrot p hp.1 e' he'
  have hroot (x : ℝ≥0∞) : (x ^ (1 / p)) ^ p = x := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 3 := by linarith only [N.cast_nonneg (α := ℝ)]
  have hD0 : 0 < D := by positivity
  rcases le_or_gt m₁ m with hm | hm
  · let S (k : ℕ) : ℝ≥0∞ := inviscidStructureFn M e' p (max 2 (k : ℤ)) (le_max_left _ _)
    have hS (k : ℕ) (hk : 2 ≤ (k : ℤ)) : S k = inviscidStructureFn M e' p k hk := by
      simp only [S, max_eq_right hk]
    have hm2 : ∀ k, m₁ ≤ k → 2 ≤ (k : ℤ) := fun k hk ↦ by have := (le_max_left m₀ r).trans hk; omega
    have key := HI K (Metric.cthickening δ K) hK (Metric.cthickening_mono hrad K) p hp
      (fun k K' ↦ oscMoment M ξ p k K' ^ (1 / p)) S
      (fun k n _ hkn ↦ hmono _ _ _ (by omega)) (fun k _ ↦ hlow _ _)
      (fun k _ K' _ ↦ HC γ hγ hle.2.1 M hM hrot ξ hξ p hp.1 k K')
      (fun k hk K' _ hK' ↦ by
        have hk1 : m₁ ≤ k := hk.trans (Nat.sub_le _ _)
        rw [hS k (hm2 k hk1)]
        exact HR M hM hrot ξ hξ p hp e' he' k ((le_max_left _ _).trans hk1) (hm2 k hk1) K'
          ((Metric.self_subset_cthickening _).trans hK') _ rfl) m hm
    simp only [hroot] at key
    rw [hS m (hm2 m hm)] at key
    refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hmono _ _ _ (by omega)))
    have hmN' : (m : ℝ) + 3 ≤ (N : ℝ) + 3 := by exact_mod_cast (by omega : m + 3 ≤ N + 3)
    exact mul_le_mul (by linarith only [hD0]) ((Real.rpow_le_rpow (by positivity) hmN' hCK.le).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hD0]))) (by positivity) (by positivity)
  · have h1 := ENNReal.rpow_le_rpow (HC γ hγ hle.2.1 M hM hrot ξ hξ p hp.1 m K) hp0.le
    rw [hroot, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h1
    refine h1.trans (le_trans ?_ (mul_le_mul' le_rfl (hlow N hN)))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (√d * 3 ^ m) ^ p ≤ (max 1 √d * 3 ^ m₁) ^ P :=
      (Real.rpow_le_rpow (by positivity) (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ (by norm_num) hm.le)
        (by positivity) (by positivity)) hp0.le).trans (Real.rpow_le_rpow_of_exponent_le hb1 hp.2)
    have h3 : 1 ≤ (4 / 3 : ℝ) ^ P * (3 / 4 : ℝ) ^ p := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4 / 3) hp.2) (by positivity))
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc (√d * 3 ^ m) ^ p ≤ (max 1 √d * 3 ^ m₁) ^ P * ((4 / 3 : ℝ) ^ P * (3 / 4 : ℝ) ^ p) :=
          h2.trans (le_mul_of_one_le_right (by positivity) h3)
      _ = D * (3 / 4 : ℝ) ^ p := by rw [hD]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (by linarith only [hCK] : D ≤ CK + D).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hN1 (by positivity)))

/-- **Proposition 6.5(a)**, in the form of clause (a) of `oscillations_increments`, for all orders `p ∈ [1, P]`: `C_K` and the
threshold `N₀` are chosen before the law, the slope and the order. The oscillations are a.e. measurable and
`𝒮⁰_p(N) < ∞`. -/
theorem exists_sum_osc_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∃ CK : ℝ, 0 < CK ∧ ∃ N0 : ℕ, ∃ _hN0 : 2 ≤ N0,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ p ∈ Set.Icc 1 P,
        ∀ e' : Vec d, vecNorm e' = 1 → ∀ N : ℕ, ∀ hN : N0 ≤ N,
          let cells : Set (Fin d → ℤ) := {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧
            (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩ K).Nonempty}
          let oscI : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
            (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam
              (inviscidSolution 0 ξ ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p
          (∀ y ∈ cells, AEMeasurable (oscI y) M.P.toMeasure) ∧
          inviscidStructureFn M e' p N (by omega) < ⊤ ∧
          ∑ᶠ y ∈ cells, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) * ∫⁻ ω, oscI y ω ∂M.P.toMeasure ≤
            ENNReal.ofReal (CK * ((N : ℝ) + 3) ^ CK) * inviscidStructureFn M e' p N (by omega) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_oscMoment_le d hd cstar hcstar P hP
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_aemeasurable_ediam d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, H₃⟩ := Growth.exists_inviscidStructureFn_directions d hd cstar hcstar P
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle K hK hKD ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨CK, hCK, H₁⟩ := H₁ γ hγ hle.1 K hK hKD
  refine ⟨CK, hCK, 2, le_rfl, fun M hM hrot ξ hξ p hp e' he' N hN ↦ ⟨fun y _ ↦ ?_, ?_, ?_⟩⟩
  · exact ((H₂ γ hγ hle.2.1 M hM hrot ξ _).const_mul _).pow_const p
  · obtain ⟨-, -, -, hF, -, hR, -⟩ := H₃ γ hγ hle.2.2 M hM hrot p hp.1 hp.2 e' he' N (by omega)
    exact hR.trans_lt hF
  · exact H₁ M hM hrot ξ hξ p hp e' he' N N le_rfl (by omega)

end ScalarMultifractal.Oscillation.Recursion
