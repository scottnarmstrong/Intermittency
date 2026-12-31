module

public import AnomalousScaling.Weighted.Weights.Bounds
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.Tactic.FieldSimp

/-!
# Range conditions for integration over the tree

The block length and smallness conditions of
`sections/08-weighted.tex:533–535,550–551,622–628`.
-/

public section

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- The tree numerics with an explicit squared-threshold budget for the weights. -/
theorem exists_tree_numerics_of_weight_budget (d : ℕ) {κ cstar cT csg Csl Cex Cbw Cδ C' b' K D : ℝ}
    (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) (hcT : 0 < cT) (hcsg : 0 < csg)
    (hsl : 1 ≤ Csl) (hex : 1 ≤ Cex) (hbw : 1 ≤ Cbw) (hC' : 0 < C') (hb' : 0 < b')
    (hK : 0 ≤ K) (hK₅ : K ≤ 5) (hD : 48 ≤ D) (hδex : D * Cex ≤ Cδ) :
    ∃ R > (0 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ p →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      R * (p * h) ≤ csg * (thetaOne cT cstar γ h) ^ 2 →
      ∀ {ς : ℝ}, 0 ≤ ς → ς ≤ C' * γ ^ b' →
        let θ := thetaOne cT cstar γ h
        let q := shellRatio γ h
        let CΦ := 4 * (1 + Csl * chiConstant d + K * badConstant d h)
        let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
        Cex ≤ (h : ℝ) ∧ 0 < h ∧ 0 < θ ∧
        0 < q ∧ q ≤ 1 / 4 ∧ 1 ≤ CΦ ∧
        CΦ ^ p * 2 * Real.exp (-(csg * θ ^ 2 / 32)) ≤ 1 ∧
        4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ ^ 2 / 2) ∧
        Cbw * p ≤ (3 / 2) * (csg / 128) * θ ^ 2 ∧
        ε ≤ 2 / D ∧ ς ≤ 1 ∧
        Csl * chiConstant d * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 7 / 512 + 4 / D := by
  have hD₀ : 0 < D := by linarith only [hD]
  let A := cT * Real.sqrt cstar
  let B := 4 * (1 + Csl * chiConstant d + 10)
  let β := 1 + (d : ℝ) / 2
  let L := Real.log B + β * Real.log 3
  let R := 256 * (Real.log 4 + 3 * L + Cbw + 1)
  let E := 4 / Real.log 3 + 1
  let δ := (512 * (1 + Csl * chiConstant d))⁻¹
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  have hc : 0 ≤ Csl * chiConstant d := mul_nonneg (zero_le_one.trans hsl) hχ
  have hA : 0 < A := mul_pos hcT (Real.sqrt_pos.2 hcstar)
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hc]
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg hB)
    (mul_nonneg hβ (Real.log_nonneg (by norm_num)))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hE : 1 ≤ E := le_add_of_nonneg_left (by positivity)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : δ ≤ 1 := inv_le_one₀ (by positivity) |>.2
    (by linarith only [hc])
  obtain ⟨γ₁, hγ₁, hγ₁max, ht₁⟩ := Range.exists_block_length_threshold hκ
    (max 4 (D * Cex * E)) one_pos 0 one_pos
  obtain ⟨γ₂, hγ₂, _, ht₂⟩ := Range.exists_block_length_threshold hκ 0 hb' 0
    (show 0 < δ / C' by positivity)
  refine ⟨R, hR, min γ₁ (min γ₂ δ), ⟨lt_min hγ₁ (lt_min hγ₂ hδ), (min_le_left _ _).trans hγ₁max⟩, ?_⟩
  intro γ p hγ hγle hp h hh hcap ς _ hς θ q CΦ ε
  have hγδ : γ ≤ δ := hγle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hheight, _⟩ := ht₁ γ hγ (hγle.trans (min_le_left _ _)) h hh
  have hh₄ : (4 : ℝ) ≤ h := (le_max_left _ _).trans hheight
  have hh₀ : 0 < h := Nat.cast_pos.mp (by linarith only [hh₄] : (0 : ℝ) < h)
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr hh₀
  have hh₁ : (1 : ℝ) ≤ h := by linarith only [hh₄]
  have hbig := (le_max_right _ _).trans hheight
  have hhex : Cex ≤ (h : ℝ) := le_trans (by
    calc
      _ ≤ Cex * E := le_mul_of_one_le_right (zero_le_one.trans hex) hE
      _ ≤ D * (Cex * E) := le_mul_of_one_le_left (by positivity) (by linarith only [hD])
      _ = _ := by ring) hbig
  have hθ : θ = A / (Real.sqrt γ * h) := by
    unfold θ thetaOne A
    rw [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  have hθpos : 0 < θ := hθ ▸ div_pos hA (by positivity)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₄ : q ≤ 1 / 4 := by
    have hg : γ ≤ 1 / 256 := hγle.trans ((min_le_left _ _).trans hγ₁max)
    have hmul := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - γ by linarith only [hg]) hhpos.le
    change (3 : ℝ) ^ (-(1 - γ) * (h : ℝ)) ≤ _
    calc
      _ ≤ (3 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hmul, hh₄])
      _ ≤ 1 / 4 := by norm_num
  have hP : 1 ≤ (3 : ℝ) ^ (β * h) := Real.one_le_rpow (by norm_num) (by positivity)
  have hΦ : 1 ≤ CΦ := by
    dsimp only [CΦ]
    linarith only [hc, mul_nonneg hK (badConstant_pos d h).le]
  have hΦB : CΦ ≤ B * (3 : ℝ) ^ (β * h) := by
    have H := mul_le_mul_of_nonneg_left hP (show 0 ≤ 1 + Csl * chiConstant d by positivity)
    have HK := mul_le_mul_of_nonneg_right hK₅ (badConstant_pos d h).le
    dsimp only [CΦ, B, badConstant, β] at H HK ⊢
    linarith only [H, HK]
  have hlog := Real.log_le_log (zero_lt_one.trans_le hΦ) hΦB
  rw [Real.log_mul (zero_lt_one.trans_le hB).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_rpow (by norm_num)] at hlog
  have hlog' : Real.log CΦ ≤ L * h := by
    dsimp only [L]
    nlinarith only [hlog, le_mul_of_one_le_right (Real.log_nonneg hB) hh₁]
  obtain ⟨hRare, hLarge, hBw⟩ :=
    weight_threshold_bounds_of_budget hcsg hΦ hL hbw hp hh₀ hlog' hcap
  have hςδ : ς ≤ δ := hς.trans (by
    have H := (ht₂ γ hγ (hγle.trans ((min_le_right _ _).trans (min_le_left _ _))) h hh).2
    rw [Real.rpow_zero, mul_one, le_div_iff₀ hC', mul_comm] at H
    exact H)
  have hε : ε ≤ 2 / D := by
    have H : (3 : ℝ) ^ (-((h : ℝ) / 4)) ≤ (4 / Real.log 3) / h := by
      rw [Real.rpow_def_of_pos (by norm_num), show Real.log 3 * (-((h : ℝ) / 4)) =
        -(Real.log 3 * (h : ℝ) / 4) by ring, Real.exp_neg]
      calc
        _ ≤ (Real.log 3 * (h : ℝ) / 4)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp (Real.log 3 * (h : ℝ) / 4)])
        _ = _ := by field_simp
    have H' : Cex * (E / h) ≤ 1 / D := by
      rw [← mul_div_assoc, div_le_div_iff₀ hhpos hD₀, one_mul]
      calc
        Cex * E * D = D * Cex * E := by ring
        _ ≤ _ := hbig
    have hCex : 0 < Cex := zero_lt_one.trans_le hex
    have hδ0 : 0 < Cδ := (by positivity : 0 < D * Cex).trans_le hδex
    have heq : Cex * Cδ⁻¹ ≤ 1 / D := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hδ0 hD₀]
      simpa only [one_mul, mul_comm Cex] using hδex
    have htwo : (2 : ℝ) / D = 2 * (1 / D) := by ring
    dsimp only [ε, E] at H' ⊢
    nlinarith only [mul_le_mul_of_nonneg_left H hCex.le, H', heq, htwo,
      show Cex * ((4 / Real.log 3 + 1) / h) =
        Cex * ((4 / Real.log 3) / h) + Cex * (h : ℝ)⁻¹ by ring]
  refine ⟨hhex, hh₀, hθpos, hq, hq₄, hΦ, hRare, hLarge, hBw,
    hε, hςδ.trans hδ₁, ?_⟩
  have hδEq : 512 * (1 + Csl * chiConstant d) * δ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have hterm := mul_le_mul_of_nonneg_left (add_le_add hςδ (mul_le_mul_of_nonneg_left hγδ
    (by norm_num : (0 : ℝ) ≤ 2))) hc
  have hfour : (4 : ℝ) / D = 2 * (2 / D) := by ring
  nlinarith only [hterm, hδEq, hγδ, hε, hfour, mul_nonneg hc hδ.le]

/-- Common block-length threshold for the tree weight and error budgets. -/
theorem exists_tree_numerics_of_budgets (d : ℕ) {κ cstar cT csg Csl Cex Cbw Cδ C' b' K D : ℝ}
    (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) (hcT : 0 < cT) (hcsg : 0 < csg)
    (hsl : 1 ≤ Csl) (hex : 1 ≤ Cex) (hbw : 1 ≤ Cbw) (hC' : 0 < C') (hb' : 0 < b')
    (hK : 0 ≤ K) (hK₅ : K ≤ 5) (hD : 48 ≤ D) (hδex : D * Cex ≤ Cδ) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p c : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ p →
      0 ≤ c → c ≤ 1 → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {ς : ℝ}, 0 ≤ ς → ς ≤ C' * γ ^ b' →
        let θ := thetaOne cT cstar γ h
        let q := shellRatio γ h
        let CΦ := 4 * (1 + Csl * chiConstant d + K * badConstant d h)
        let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
        Cex ≤ (h : ℝ) ∧ 0 < h ∧ p ^ 2 * γ * h ≤ 1 ∧ 0 < θ ∧
        0 < q ∧ q ≤ 1 / 4 ∧ 1 ≤ CΦ ∧
        CΦ ^ p * 2 * Real.exp (-(csg * θ ^ 2 / 32)) ≤ 1 ∧
        4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ ^ 2 / 2) ∧
        Cbw * p ≤ (3 / 2) * (csg / 128) * θ ^ 2 ∧
        ε ≤ 2 / D ∧ ς ≤ 1 ∧
        Csl * chiConstant d * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 7 / 512 + 4 / D := by
  obtain ⟨R, hR, γ₀, hγ₀, H⟩ :=
    exists_tree_numerics_of_weight_budget d hκ hcstar hcT hcsg hsl hex hbw hC' hb' hK hK₅ hD hδex
  let A := cT * Real.sqrt cstar
  let u := csg * A ^ 2 / R
  have hu : 0 < u := by dsimp only [u, A]; positivity
  obtain ⟨γ₁, hγ₁, _, hsmall⟩ :=
    Range.exists_block_length_threshold hκ 1 one_pos 5 (show 0 < u ^ 2 by positivity)
  refine ⟨min γ₀ γ₁, ⟨lt_min hγ₀.1 hγ₁, (min_le_left _ _).trans hγ₀.2⟩, ?_⟩
  intro γ p c hγ hγle hp hc0 hc1 hr h hh ς hς0 hς
  obtain ⟨hh₁, hsmall⟩ := hsmall γ hγ (hγle.trans (min_le_right _ _)) h hh
  have hhpos : (0 : ℝ) < h := zero_lt_one.trans_le hh₁
  have hrp : p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2) : ℝ) := by
    simpa only [← hh, Int.cast_natCast] using hr
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hrp
  have hrp₂ := (sq_le_sq₀ (by positivity : 0 ≤ p * Real.sqrt (γ * h)) hc0).mpr hrp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hrp₂
  have hp2 : p ^ 2 * γ * h ≤ 1 := hrp₂.trans (by
    simpa only [one_pow] using (sq_le_sq₀ hc0 zero_le_one).mpr hc1)
  have hp3 : p * γ * (h : ℝ) ^ 3 ≤ u := by
    apply le_of_sq_le_sq _ hu.le
    rw [show (p * γ * (h : ℝ) ^ 3) ^ 2 =
      (p ^ 2 * γ * h) * (γ * (h : ℝ) ^ 5) by ring]
    simp only [Real.rpow_one, Real.rpow_ofNat] at hsmall
    exact (mul_le_mul_of_nonneg_right hp2 (by positivity)).trans (by simpa only [one_mul])
  have hθ : (thetaOne cT cstar γ h) ^ 2 * (γ * (h : ℝ) ^ 2) = A ^ 2 := by
    unfold thetaOne A
    simp only [mul_pow, inv_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hcstar.le]
    field_simp
  have hcap : R * (p * h) ≤ csg * (thetaOne cT cstar γ h) ^ 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < γ * (h : ℝ) ^ 2)
    rw [mul_assoc csg, hθ]
    calc
      _ = R * (p * γ * (h : ℝ) ^ 3) := by ring
      _ ≤ R * u := mul_le_mul_of_nonneg_left hp3 hR.le
      _ = _ := mul_div_cancel₀ _ hR.ne'
  obtain ⟨hhex, hh₀, hθpos, hq, hq₄, hΦ, hRare, hLarge, hBw, hε, hς₁, hsum⟩ :=
    H hγ (hγle.trans (min_le_left _ _)) hp hh hcap hς0 hς
  exact ⟨hhex, hh₀, hp2, hθpos, hq, hq₄, hΦ, hRare, hLarge, hBw, hε, hς₁, hsum⟩

/-- After fixing the profile parameters, the range gives the scalar bounds for
the shell weights and the one-step recursion. -/
theorem exists_tree_numerics (d : ℕ) {κ cstar cT csg Csl Cex Cbw C' b' : ℝ}
    (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) (hcT : 0 < cT) (hcsg : 0 < csg)
    (hsl : 1 ≤ Csl) (hex : 1 ≤ Cex) (hbw : 1 ≤ Cbw) (hC' : 0 < C') (hb' : 0 < b') :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p c : ℝ}, c ∈ Set.Ioc (0 : ℝ) 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {ς : ℝ}, 0 ≤ ς → ς ≤ C' * γ ^ b' →
        let θ := thetaOne cT cstar γ h
        let q := shellRatio γ h
        let CΦ := phiCoefficient Csl (chiConstant d) (badConstant d h)
        let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + (48 * Cex)⁻¹)
        Cex ≤ (h : ℝ) ∧ 0 < h ∧ p ^ 2 * γ * h ≤ 1 ∧ 0 < θ ∧
        0 < q ∧ q ≤ 1 / 4 ∧ 1 ≤ CΦ ∧
        CΦ ^ p * 2 * Real.exp (-(csg * θ ^ 2 / 32)) ≤ 1 ∧
        4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ ^ 2 / 2) ∧
        ς ≤ 1 ∧ Csl * chiConstant d * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 1 / 4 := by
  obtain ⟨γ₀, hγ₀, H⟩ :=
    exists_tree_numerics_of_budgets (K := 2) (D := 48) (Cδ := 48 * Cex) d
      hκ hcstar hcT hcsg hsl hex hbw hC' hb' (by norm_num) (by norm_num) le_rfl le_rfl
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p c hc hr h hh ς hς₀ hς
  obtain ⟨hhex, hh₀, hp2, hθ, hq, hq₄, hΦ, hRare, hLarge, _, _, hς₁, hΓ⟩ :=
    H hr.1 hr.2.1 (one_le_two.trans hr.2.2.1) hc.1.le hc.2 hr.2.2.2 hh hς₀ hς
  exact ⟨hhex, hh₀, hp2, hθ, hq, hq₄, hΦ, hRare, hLarge, hς₁,
    hΓ.trans (by norm_num)⟩

end AnomalousScaling.Weighted
