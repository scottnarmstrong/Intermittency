module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import AnomalousScaling.Frozen.Defs.growthExponent
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Frozen.inviscidStructureFn_two
import QuenchedIntermittency.Ext.UpdB.Extended.Range
import ScalarMultifractal.Pressure.Join.Exponent

/-!
# The exponents `ξ_p` for the forced damped scalar

`sections/02-results.tex:274-286` and `sections/14-forced.tex:170` (printed Section 13): the facts
on the exponents `ξ_p`, `2 ≤ p ≤ c (γh)^{-1/2}`, for every small constant `c`, and the value
`ξ₂ = γ`. They are consequences of *The intermittent field*, Theorem 3.4(b),(c).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency

namespace ScalarMultifractal.Forced

/-- `γ A_d(p) (1 + C / h) < p / 2` in the range `p ≤ c (γh)^{-1/2}`, `c (1 + C) ≤ 1`. -/
private theorem growth_lt_half {d : ℕ} {γ h p c C : ℝ} (hγ : 0 < γ) (hh : 1 ≤ h) (hp : 2 ≤ p)
    (hc : 0 < c)
    (hC : 0 < C) (hcC : c * (1 + C) ≤ 1) (hpc : p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ))) :
    γ * growthExponent d p * (1 + C / h) < p / 2 := by
  have hγh : 0 < γ * h := by positivity
  -- `p √(γh) ≤ c`
  have h1 : p * √(γ * h) ≤ c := by
    rwa [Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hγh)] at hpc
  have h2 : p ^ 2 * (γ * h) ≤ c ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hγh.le] using pow_le_pow_left₀ (by positivity) h1 2
  have h3 : p ^ 2 * γ ≤
    c ^ 2 := by nlinarith only [h2, mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ p ^ 2 * γ)]
  have hA : growthExponent d p ≤ p ^ 2 / 2 := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [growthExponent, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith only [mul_nonneg (mul_nonneg hd0 (by linarith : 0 ≤ p)) (by linarith : 0 ≤ p - 1),
      sq_nonneg p]
  have hc1 : c ≤ 1 := by nlinarith only [hcC, mul_pos hc hC]
  calc γ * growthExponent d p * (1 + C / h) ≤ γ * (p ^ 2 / 2) * (1 + C) := by
        gcongr; exact div_le_self hC.le hh
    _ = p ^ 2 * γ * (1 + C) / 2 := by ring
    _ ≤ c ^ 2 * (1 + C) / 2 := by gcongr
    _ = c * (c * (1 + C)) / 2 := by ring
    _ ≤ 1 / 2 := by nlinarith only [hc, hc1, hcC]
    _ < p / 2 := by linarith

/-- **`ξ₂ = γ`** (*The intermittent field*, (3.14)): the inviscid exponent of order two. -/
theorem exists_isInviscidExponent_two_iff (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ x : ℝ, IsInviscidExponent M 2 x ↔ x = γ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, hγ0, H⟩ := inviscidStructureFn_two d hd cstar hcstar
  refine ⟨γ0, hγ0, fun γ hγ hle M hM hrot ↦ order_isInviscidExponent_iff fun e' he ↦ ?_⟩
  obtain ⟨cγ, Cγ, hcγ, -, H⟩ := H γ hγ hle
  obtain ⟨hb, hlim⟩ := H M hM hrot e' he
  refine ⟨fun N hN ↦ ⟨(ENNReal.ofReal_pos.2 ?_).trans_le (hb N hN).1,
    (hb N hN).2.trans_lt ENNReal.ofReal_lt_top⟩, hlim⟩
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  positivity

/-- **The exponents in Theorem 3.21** (`sections/02-results.tex:274-286`). For every constant
`c ≤ c₀` and small `γ`, the exponents `ξ_p` are defined on `[2, P]`, `P = c (γh)^{-1/2} > 2`; there
`ξ` is convex, `ξ_p / p` is nondecreasing and `0 < ξ_p < p / 2`. If `γ ≤ γ2` then `P ≥ 4` and
`ξ₄ - 2γ = 4γ / (d + 2) + O(γ / h) > 0`. -/
theorem forcedScalar_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ c ∈ Set.Ioc 0 c₀, ∃ γ1 γ2 : ℝ, 0 < γ2 ∧ γ2 ≤ γ1 ∧ γ1 ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let P : ℝ := c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      2 < P ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ, (∀ p ∈ Set.Icc 2 P, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξe p) ∧
        ConvexOn ℝ (Set.Icc 2 P) ξe ∧ MonotoneOn (fun p ↦ ξe p / p) (Set.Icc 2 P) ∧
        (∀ p ∈ Set.Icc 2 P, 0 < ξe p ∧ ξe p < p / 2) ∧
        (γ ≤ γ2 → 4 ≤ P ∧ |ξe 4 - 2 * γ - 4 * γ / (d + 2)| ≤ C * γ / blockLength κ γ ∧
          0 < ξe 4 - 2 * γ) := by
  obtain ⟨crg, C, hcrg, hC, H⟩ := Pressure.Join.exists_isInviscidExponent_iff d hd cstar hcstar κ hκ
  refine ⟨min crg (1 + C)⁻¹, 3 * C, by positivity, by positivity, fun c ⟨hc, hcle⟩ ↦ ?_⟩
  obtain ⟨hc1, hc2⟩ := le_min_iff.1 hcle
  have hcC : c * (1 + C) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hc2.trans_eq (one_div _).symm)
  obtain ⟨γ₁, hγ₁, H⟩ := H (4 * crg / c)
  obtain ⟨γ₂, hγ₂, hγ₂', HB⟩ := exconv_blockLength_threshold hκ.1 (C * (d + 2) + 1) one_pos
  refine ⟨min γ₁ γ₂, min γ₁ γ₂, by positivity, le_rfl, (min_le_right _ _).trans (by linarith),
    fun γ hγ hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  obtain ⟨hPs, _, H⟩ := H γ hγ hle₁
  have hh := (HB γ hγ hle₂).1
  have hCd : 0 < C * ((d : ℝ) + 2) := by positivity
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by linarith
  generalize (blockLength κ γ : ℝ) = h at *
  have hh0 : 0 < h := by linarith
  intro P
  have hX : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
  have hP4 : 4 ≤ P := by
    rw [div_le_iff₀ hc] at hPs
    exact le_of_mul_le_mul_left (by linarith : crg * 4 ≤ crg * (c * (γ * h) ^ (-(1 / 2 : ℝ)))) hcrg
  have hPle : P ≤ crg * (γ * h) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hc1 hX.le
  have hsub : Set.Icc 2 P ⊆ Set.Icc 2 (crg * (γ * h) ^ (-(1 / 2 : ℝ))) :=
    Set.Icc_subset_Icc_right hPle
  refine ⟨by linarith, fun M hM hrot ↦ ?_⟩
  obtain ⟨ξ, hiff, -, hconv, hmono, hbd, -⟩ := H M hM hrot
  refine ⟨ξ, fun p hp ↦ hiff p hp.1 (hsub hp).2, hconv.subset hsub (convex_Icc _ _),
    hmono.mono hsub,
    fun p hp ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨hP4, ?_⟩⟩
  · have hp0 : 0 < p := by linarith [hp.1]
    exact (by positivity : 0 < p * γ / 2).trans_le
      ((le_max_left _ _).trans (hbd p hp.1 (hsub hp).2).1)
  · exact (hbd p hp.1 (hsub hp).2).2.trans_lt (growth_lt_half hγ hh1 hp.1 hc hC hcC hp.2)
  · obtain ⟨hlow, hup⟩ := hbd 4 (by norm_num) (hP4.trans hPle)
    replace hlow := (le_max_right _ _).trans hlow
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hA : growthExponent d 4 = 2 + 4 / ((d : ℝ) + 2) := by
      rw [growthExponent]; field_simp; ring
    have hA3 : 4 / ((d : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hsmall : 3 * C * γ / h < 4 * γ / (d + 2) := by
      rw [div_lt_div_iff₀ hh0 (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hh hγ.le, hγ, mul_pos hγ hCd]
    have herr : γ * growthExponent d 4 * (C / h) ≤ 3 * C * γ / h := by
      calc γ * growthExponent d 4 * (C / h) ≤ γ * 3 * (C / h) := by gcongr; linarith
        _ = 3 * C * γ / h := by ring
    have hmain : γ * growthExponent d 4 = 2 * γ + 4 * γ / (d + 2) := by rw [hA]; ring
    have habs : |ξ 4 - 2 * γ - 4 * γ / (d + 2)| ≤ 3 * C * γ / h := by
      rw [abs_le]
      constructor <;> linarith
    exact ⟨habs, by linarith [(abs_le.1 habs).1]⟩

end ScalarMultifractal.Forced
