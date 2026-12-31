module

public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Common.Range.Arithmetic

/-!
# Comparing the profiles of a root expansion

The norm `𝔫_q` of an expansion with rate zero and radii `𝔯_*` depends on the order `p` only through
the profile `𝔱_{𝔯_*} = C_𝔱 √(pγ) e^{𝔯_*²/p}` (`07:62`). For `1 ≤ p ≤ p'` with `p' ≥ 2` and
`𝔱_{𝔯_*}(p') ≤ 2 C_𝔱 √(p'γ)` (`07:67`), the profile at `p` is at most four times the profile at
`p'`, so the norm at `p` is at most `4^N` times the norm at `p'` for degrees at most `N`.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

/-- `𝔱_𝔯(p) ≤ 4 𝔱_𝔯(p')` for `1 ≤ p ≤ p'`, `2 ≤ p'` and `𝔱_𝔯(2) ≤ 2 C_𝔱 √(2γ)`. -/
theorem tProfile_le_four_mul {Ct γ r p p' : ℝ} (hCt : 0 < Ct) (hγ : 0 < γ) (hp : 1 ≤ p)
    (hpp : p ≤ p') (h2 : 2 ≤ p') (h : tProfile Ct 2 γ r ≤ 2 * Ct * Real.sqrt (2 * γ)) :
    tProfile Ct p γ r ≤ 4 * tProfile Ct p' γ r := by
  have hs : 0 < Ct * Real.sqrt (2 * γ) := by positivity
  have he : Real.exp (r ^ 2 / 2) ≤ 2 := by
    unfold tProfile at h
    nlinarith only [h, hs]
  have h4 : Real.exp (r ^ 2 / p) ≤ 4 := by
    refine (Real.exp_le_exp.2 (show r ^ 2 / p ≤ r ^ 2 / 2 + r ^ 2 / 2 by
      have := div_le_self (sq_nonneg r) hp
      linarith only [this])).trans ?_
    rw [Real.exp_add]
    nlinarith only [he, Real.exp_pos (r ^ 2 / 2)]
  have hsq : Real.sqrt (p * γ) ≤ Real.sqrt (p' * γ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpp hγ.le)
  have hex : 1 ≤ Real.exp (r ^ 2 / p') := Real.one_le_exp (by positivity)
  have hs' : 0 ≤ Ct * Real.sqrt (p' * γ) := by positivity
  unfold tProfile
  calc Ct * Real.sqrt (p * γ) * Real.exp (r ^ 2 / p)
      ≤ (Ct * Real.sqrt (p' * γ)) * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hCt.le) h4 (Real.exp_pos _).le hs'
    _ ≤ 4 * (Ct * Real.sqrt (p' * γ) * Real.exp (r ^ 2 / p')) := by
        nlinarith only [mul_le_mul_of_nonneg_left hex hs']

/-- For `p ≥ 1` in `𝓡_1(c, ·)` and small `γ`: the order `max p 2` is in the range of Definition 3.1
(`2 ≤ c (γh)^{-1/2}`), and the profile at `p` is at most four times the one at `max p 2`. -/
theorem exists_orderOne_threshold {κ cstar : ℝ} (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) {c : ℝ}
    (hc : 0 < c) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ p : ℝ, 0 < γ → γ ≤ γ₁ → 1 ≤ p →
      2 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ cT : ℝ, 0 ≤ cT → cT ≤ 1 → ∀ Ct : ℝ, 1 ≤ Ct →
        radiusProfile Ct p γ (rStar cT cstar γ h) 0 ≤
          4 * radiusProfile Ct (max p 2) γ (rStar cT cstar γ h) 0 := by
  obtain ⟨γP, hγP, hProf⟩ := tProfile_rStar_le hκ hcstar
  obtain ⟨γB, hγB, hγB', hB⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 0
    (one_pos : (0 : ℝ) < 1) 1 (show 0 < (c / 2) ^ 2 by positivity)
  refine ⟨min γP γB, lt_min hγP hγB, fun γ p hγ hγ1 hp ↦ ⟨?_, fun h hh cT hcT hcT1 Ct hCt ↦ ?_⟩⟩
  · have hnon : 0 ≤ blockLength κ γ :=
      Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))
    have hh : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hnon
    have hγ' : γ ≤ γB := hγ1.trans (min_le_right _ _)
    have h4 := AnomalousScaling.Range.four_le_block_length (κ := κ) hγ (hγ'.trans hγB') hκ hh
    have hw := (hB γ hγ hγ' _ hh).2
    rw [Real.rpow_one, Real.rpow_one] at hw
    have hH : (blockLength κ γ : ℝ) = ((blockLength κ γ).toNat : ℝ) := by exact_mod_cast hh.symm
    have hHp : (4 : ℝ) ≤ blockLength κ γ := by rw [hH]; exact_mod_cast h4
    have hpos : 0 < γ * (blockLength κ γ : ℝ) := by positivity
    have hsq : Real.sqrt (γ * blockLength κ γ) ≤ c / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rwa [hH]⟩
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hpos)]
    linarith only [hsq]
  · have hγ' : γ ≤ γP := hγ1.trans (min_le_left _ _)
    have h2 := hProf γ hγ hγ' h hh cT hcT hcT1 Ct 2 (by linarith only [hCt]) le_rfl
    unfold radiusProfile
    rw [pow_zero, one_mul, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (tProfile_le_four_mul (by linarith only [hCt]) hγ hp
      (le_max_left _ _) (le_max_right _ _) h2)

end AnomalousScaling.Root

namespace AnomalousScaling.Root.Algebra

namespace PureIndex

variable {Atom : Type*}

theorem profile_eq_pow (i : PureIndex Atom) (CX : ℝ) (P : ℕ → ℝ≥0∞) (hr : i.rate = 0)
    (h0 : ∀ k ∈ i.factors, k.2 = 0) : i.profile CX P = P 0 ^ i.factors.length := by
  rw [profile, hr, List.map_congr_left fun k hk ↦ congrArg P (h0 k hk)]
  simp

end PureIndex

namespace Expansion

variable {Ω Atom ι : Type*} {Y : Ω → ℝ≥0∞} {m : MeasurableSpace Ω} [Countable ι]
  {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞} {μ : @Measure Ω m}
  {error : Atom × ℕ → Ω → ℝ≥0∞}

/-- The norm of an expansion of rate zero, degree at most `N` and base radii is `K^N`-Lipschitz in
the base profile. -/
theorem norm_le_pow_mul_norm_of_profile (E : Expansion ι μ outside countExp error Y) (CX : ℝ)
    {P P' : ℕ → ℝ≥0∞} {K : ℝ≥0∞} {N : ℕ} (hK : 1 ≤ K) (hP : P 0 ≤ K * P' 0)
    (hind : ∀ i, (E.index i).rate = 0 ∧ (E.index i).factors.length ≤ N ∧
      ∀ k ∈ (E.index i).factors, k.2 = 0) (q : ℝ≥0∞) :
    E.norm CX P q ≤ K ^ N * E.norm CX P' q := by
  unfold norm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  obtain ⟨hr, hN, h0⟩ := hind i
  rw [PureIndex.profile_eq_pow _ _ _ hr h0, PureIndex.profile_eq_pow _ _ _ hr h0, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  calc P 0 ^ (E.index i).factors.length
      ≤ (K * P' 0) ^ (E.index i).factors.length := pow_le_pow_left' hP _
    _ = K ^ (E.index i).factors.length * P' 0 ^ (E.index i).factors.length := mul_pow _ _ _
    _ ≤ K ^ N * P' 0 ^ (E.index i).factors.length :=
        mul_le_mul_left (pow_le_pow_right₀ hK hN) _

end Expansion
end AnomalousScaling.Root.Algebra
