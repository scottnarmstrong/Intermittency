module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Frozen.inner_smallest_scale

/-!
# The maximum of the robust means under almost monotonicity

The bound on `𝖬_{b-2}` used in AZ `sections/08-weighted.tex:733`: the induction of
`08:704` on Lemma l.wt.leaf, the lower bound `𝒮_p ≥ (3/4)^p` of Proposition p.inner(b) and
`𝒮_p(m_a) ≤ 2 𝒮_p(m_b)` for `a ≤ b`. Lemma l.wt.leaf enters as the interface statement
`AnomalousScaling.Interfaces.wtLeafStmt`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- If `𝒮_p(m_a) ≤ 2 𝒮_p(m_b)` for `a ≤ b`, then `𝖬_{b-2} ≤ C^p 𝒮_p(m_b)`. -/
theorem exists_wtChildren_robustMax_le_of_if (hLeaf : AnomalousScaling.Interfaces.wtLeafStmt) (d : ℕ)
    [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ CM ≥ (1 : ℝ), ∃ cbL ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc (0 : ℝ) cbL,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ b : ℕ, (∀ a ≤ b, structureFunction M n e e' p (residueScale n h r a) ≤
        2 * structureFunction M n e e' p (residueScale n h r b)) →
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 2) ≤
        ENNReal.ofReal (CM ^ p) * structureFunction M n e e' p (residueScale n h r b) := by
  obtain ⟨Csl, hCsl, cb, hcb, H⟩ := hLeaf d hd hcstar hκ
  obtain ⟨-, γI, CI, hγI, hγI', -, Hinner⟩ := AnomalousScaling.inner_smallest_scale d hd cstar hcstar
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  have hχC : 0 ≤ chiConstant d * Csl := mul_nonneg hχ (zero_le_one.trans hCsl)
  refine ⟨3 + 4 * (chiConstant d * Csl), by linarith only [hχC], cb, hcb, fun cT hcT ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γL, hγL, H⟩ := H c hc
  refine ⟨min γL γI, ⟨lt_min hγL.1 hγI, (min_le_right ..).trans hγI'⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh e e' he he' b hS
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp' : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hroot' : ∀ x : ℝ≥0∞, (x ^ (1 / p)) ^ p = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  set S := structureFunction M n e e' p (residueScale n h r b) with hSdef
  set τ := S ^ (1 / p) with hτ
  set K : ℝ≥0∞ := ENNReal.ofReal (chiConstant d * Csl) with hK
  set U : ℝ≥0∞ := (2 * S) ^ (1 / p) with hU
  set B : ℝ≥0∞ := 2 + 2 * (K * U) with hB
  have hB1 : 1 ≤ B := le_add_right (by norm_num)
  -- the induction of `08:704`
  have hmax : ∀ k : ℤ, (∀ a : ℕ, 1 ≤ a → (a : ℤ) ≤ k →
      robustMean M M.nu γ (thetaOne cT cstar γ h) n e' p (residueScale n h r a) ^ (1 / p) ≤ B) →
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p k ^ (1 / p) ≤ B := by
    intro k hk
    have h1 : robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p k ≤ B ^ p := by
      refine max_le (ENNReal.one_le_rpow hB1 hp0) (Finset.sup_le fun a ha ↦ ?_)
      obtain ⟨ha1, hak⟩ := Finset.mem_Icc.1 ha
      lift a to ℕ using zero_le_one.trans ha1
      have h2 := ENNReal.rpow_le_rpow (hk a (by exact_mod_cast ha1) hak) hp0.le
      rwa [hroot'] at h2
    exact (ENNReal.rpow_le_rpow h1 hp').trans_eq (hroot B)
  have hmean : ∀ a : ℕ, 1 ≤ a → a ≤ b →
      robustMean M M.nu γ (thetaOne cT cstar γ h) n e' p (residueScale n h r a) ^ (1 / p) ≤ B := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha1 hab
      have hleaf := H ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩ M hM hrot h hh n r hrh e e'
        he he' (a : ℤ) (by exact_mod_cast ha1)
      have hprev : structureFunction M n e e' p (residueScale n h r ((a : ℤ) - 1)) ^ (1 / p) ≤
          U := by
        rw [← Nat.cast_one, ← Nat.cast_sub ha1]
        exact ENNReal.rpow_le_rpow (hS (a - 1) (by omega)) hp'
      have hM2 := hmax ((a : ℤ) - 2) fun j hj1 hj ↦ ih j (by omega) hj1 (by omega)
      refine hleaf.trans ((add_le_add (mul_le_mul' le_rfl hprev)
        (mul_le_mul' le_rfl hM2)).trans ?_)
      rw [hB, mul_add, ← mul_assoc (2⁻¹ : ℝ≥0∞) 2,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, two_mul]
      calc K * U + (1 + K * U) = 1 + (K * U + K * U) := by ring
        _ ≤ 2 + (K * U + K * U) := add_le_add (by norm_num) le_rfl
  have htop := hmax ((b : ℤ) - 2) fun a ha1 ha ↦ hmean a ha1 (by omega)
  -- the lower bound `𝒮_p(m_b) ≥ (3/4)^p`
  have hn : n + 2 ≤ residueScale n h r b := by
    rw [residueScale]
    have : (0 : ℤ) ≤ (b : ℤ) * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hlow : ENNReal.ofReal (3 / 4) ≤ τ := by
    obtain ⟨-, h34, hle⟩ := ((Hinner γ hr.1 (hr.2.1.trans (min_le_right ..)) M hM hrot).2 n e e'
      he he').1 _ hn p hp
    have h1 : ENNReal.ofReal (3 / 4) ^ p ≤ S := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
      exact (ENNReal.ofReal_le_ofReal h34).trans hle
    exact (hroot _).symm.trans_le (ENNReal.rpow_le_rpow h1 hp')
  have hUτ : U ≤ 2 * τ := by
    rw [hU, ENNReal.mul_rpow_of_nonneg _ _ hp']
    refine mul_le_mul' ?_ le_rfl
    exact (ENNReal.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_one hp0).2 (one_le_two.trans hp))).trans_eq (ENNReal.rpow_one _)
  have h2τ : (2 : ℝ≥0∞) ≤ 3 * τ := by
    refine le_trans ?_ (mul_le_mul' le_rfl hlow)
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hBτ : B ≤ ENNReal.ofReal (3 + 4 * (chiConstant d * Csl)) * τ := by
    have e : ENNReal.ofReal (3 + 4 * (chiConstant d * Csl)) = 3 + 4 * K := by
      rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hχC),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [e, add_mul, hB]
    refine add_le_add h2τ ?_
    calc 2 * (K * U) ≤ 2 * (K * (2 * τ)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hUτ)
      _ = 4 * K * τ := by ring
  have h5 := ENNReal.rpow_le_rpow (htop.trans hBτ) hp0.le
  have hCM : (0 : ℝ) ≤ 3 + 4 * (chiConstant d * Csl) := by linarith only [hχC]
  rwa [hroot', ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hτ, hroot',
    ENNReal.ofReal_rpow_of_nonneg hCM hp0.le] at h5

end AnomalousScaling.Weighted
