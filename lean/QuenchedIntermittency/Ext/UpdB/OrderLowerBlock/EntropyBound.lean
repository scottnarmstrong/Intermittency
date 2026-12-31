module

public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation
import QuenchedIntermittency.Ext.UpdB.OrderTilt.BoundedGap

/-! # The entropy balance of the tilted law

Section 11, Step 6f, (e.ord6.entropy) (`12-order.tex:362–366`). The `p`-th power of the
deterministic slope `a_det`, at `p = K γ^{-1/2}`, pays the likelihood cost `Λ_max` and the cost of
the good event, and leaves the growth `3^{(1-ε) Υ(K) s}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency.OrderTilt

namespace QuenchedIntermittency.OrderLowerBlock

/-- The entropy balance (e.ord6.entropy). Here `N = S L_act` is the number of the active shells,
`l₀` is the lower bound of `Λ = Υ log 3` on `[Λ₀, Λ₁]`, `ε' = ε/(8 R̄)` and `δ_ch = ε l₀/16`. The
constants are chosen in the order `R̄`, then the truncation radius `r₁`, then, after `C_g`, the
constant `c₂`; none depends on the law, on `γ` or on `s`. -/
theorem exists_tilt_entropy (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) {Λ₀ Λ₁ ε : ℝ}
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let l₀ := Real.log (1 + Real.log 3 / (2 * (d + 2)) * Λ₀ ^ 2)
    ∃ R : ℝ, 1 ≤ R ∧ ∃ r₁ : ℕ, ∀ Cg : ℝ, 0 ≤ Cg → ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧
      ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ),
      ∀ r : ℕ, r₁ ≤ r → ∀ K ∈ Set.Icc Λ₀ Λ₁, ∀ γ : ℝ, 0 < γ → 2 ≤ K / Real.sqrt γ →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε * l₀ / 48 →
      ∀ s N : ℝ, 0 ≤ s → (1 - ε / 8) * (s - Cg) ≤ N → 0 ≤ N →
      let L := cgf (truncatedStrain (d := d) cstar r) ρ.toMeasure
      let aDet := 1 / 2 * Real.exp ((1 - ε / (8 * R)) * deriv L K * Real.sqrt γ * N)
      let ΛMax := (K * deriv L K - L K + ε * l₀ / 16) * N
      c₂ ^ (K / Real.sqrt γ) * (3 : ℝ) ^ ((1 - ε) * strainProfile cstar ρ hρ K * s) ≤
        aDet ^ (K / Real.sqrt γ) * Real.exp (-(ΛMax + 3 * δ * (s + Cg))) := by
  intro l₀
  obtain ⟨C, hC, hprof⟩ := exists_profile_constants d cstar hcstar
  obtain ⟨D, hD, htr⟩ := truncatedStrain_logMGF d cstar hcstar
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl₀ : 0 < l₀ := Real.log_pos (by
    have : 0 < Real.log 3 / (2 * ((d : ℝ) + 2)) * Λ₀ ^ 2 := by positivity
    linarith only [this])
  have hΛ₁ : 0 < Λ₁ := hΛ₀.trans_le hΛ
  let R := C * Λ₁ ^ 2 / l₀ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  -- the truncation radius
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, ∀ r ≥ r₁,
      (1 + Λ₁) * (D * (1 + Λ₁) * Real.exp (D * Λ₁ ^ 2) * (3 : ℝ) ^ (-((d : ℝ) * r / 2))) ≤
        ε * l₀ / 16 := by
    have hlt : (3 : ℝ) ^ (-((d : ℝ) / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hd])
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg three_pos.le _)
      hlt).const_mul ((1 + Λ₁) * (D * (1 + Λ₁) * Real.exp (D * Λ₁ ^ 2)))
    rw [mul_zero] at ht
    obtain ⟨r₁, h⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds
      (by positivity : 0 < ε * l₀ / 16)))
    refine ⟨r₁, fun r hr ↦ (le_of_eq ?_).trans (h r hr)⟩
    have hpow : ((3 : ℝ) ^ (-((d : ℝ) / 2))) ^ r = (3 : ℝ) ^ (-((d : ℝ) * r / 2)) := by
      rw [← Real.rpow_mul_natCast three_pos.le]
      congr 1
      ring
    rw [hpow]
    ring
  refine ⟨R, hR, r₁, fun Cg hCg ↦ ?_⟩
  refine ⟨1 / 2 * Real.exp (-(C * Λ₁ ^ 2 * Cg)), by positivity, ?_, ?_⟩
  · have : Real.exp (-(C * Λ₁ ^ 2 * Cg)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ C * Λ₁ ^ 2 * Cg := by positivity
      linarith only [this])
    linarith only [this]
  intro ρ hρ r hr K hK γ hγ hp δ hδ hδl s N hs hN hN0 L aDet ΛMax
  obtain ⟨-, hlow, hup, -, -, hent, -⟩ := hprof ρ hρ Λ₀ Λ₁ hΛ₀ K hK
  obtain ⟨-, -, -, -, -, -, -, herr⟩ := htr ρ hρ r
  set LL : ℝ → ℝ := fun K ↦ Real.log 3 * strainProfile cstar ρ hρ K with hLL
  have hK0 : 0 < K := hΛ₀.trans_le hK.1
  have hlow' : l₀ ≤ LL K := hlow
  have hLL0 : 0 < LL K := hl₀.trans_le hlow'
  have hup' : LL K ≤ C * Λ₁ ^ 2 :=
    hup.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0.le hK.2 2) hC.le)
  -- the truncation error
  have he : (1 + Λ₁) * (|L K - LL K| + |deriv L K - deriv LL K|) ≤ ε * l₀ / 16 := by
    refine (mul_le_mul_of_nonneg_left ((herr K hK0.le).trans ?_) (by positivity)).trans (hr₁ r hr)
    have h1 := hK.2
    gcongr
  have he₁ := abs_nonneg (L K - LL K)
  have he₂ := abs_nonneg (deriv L K - deriv LL K)
  have heL : LL K - ε * l₀ / 16 ≤ L K := by
    have h1 := (abs_le.1 (le_refl |L K - LL K|)).1
    have h2 := mul_nonneg hΛ₁.le (add_nonneg he₁ he₂)
    linarith only [he, he₂, h1, h2]
  have heD : K * deriv L K ≤ R * LL K + ε * l₀ / 16 := by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (deriv L K - deriv LL K)) hK0.le
    have h2 := mul_le_mul_of_nonneg_right hK.2 he₂
    have h3 := mul_nonneg hΛ₁.le he₁
    have h4 : R * LL K = C * Λ₁ ^ 2 / l₀ * LL K + LL K := by simp only [R]; ring
    linarith only [he, he₁, he₂, h1, h2, h3, h4, hent, hLL0]
  -- the loss `ε' K Λ'`
  have hloss : ε / (8 * R) * (K * deriv L K) ≤ ε / 8 * LL K + ε * l₀ / 16 := by
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    refine (mul_le_mul_of_nonneg_left heD (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq (by field_simp)) (mul_le_of_le_one_left (by positivity) ?_)
    rw [div_le_one (by positivity)]
    linarith only [hR, hε₁]
  -- the exponent
  have hA : (1 - 5 * ε / 16) * LL K ≤
      L K - ε / (8 * R) * (K * deriv L K) - ε * l₀ / 16 := by
    have := mul_le_mul_of_nonneg_left hlow' hε.le
    linarith only [heL, hloss, this]
  have hexp : (1 - ε) * LL K * s - 2 * (C * Λ₁ ^ 2 * Cg) ≤
      (L K - ε / (8 * R) * (K * deriv L K) - ε * l₀ / 16) * N - 3 * δ * (s + Cg) := by
    have h1 := mul_le_mul_of_nonneg_right hA hN0
    have h2 := mul_le_mul_of_nonneg_left hN
      (mul_nonneg (by linarith only [hε₁] : 0 ≤ 1 - 5 * ε / 16) hLL0.le)
    have h3 := mul_le_mul_of_nonneg_right hδl (add_nonneg hs hCg)
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow' hε.le)
      (add_nonneg hs hCg)
    have h5 := mul_le_mul_of_nonneg_right hup' hCg
    have h6 : 0 ≤ ε * (LL K * s) := by positivity
    have h7 : 0 ≤ ε * (LL K * Cg) := by positivity
    have h8 : 0 ≤ ε * (ε * (LL K * s)) := by positivity
    have h9 : ε * (ε * (LL K * Cg)) ≤ ε * (LL K * Cg) := mul_le_of_le_one_left h7 hε₁
    have h10 : ε * (LL K * Cg) ≤ LL K * Cg := mul_le_of_le_one_left (by positivity) hε₁
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  set p := K / Real.sqrt γ with hpdef
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hpg : Real.sqrt γ * p = K := mul_div_cancel₀ _ hsq.ne'
  have hhalf : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, Real.mul_rpow (by norm_num)
    (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul, mul_assoc, mul_assoc ((1 / 2 : ℝ) ^ p),
    Real.rpow_def_of_pos three_pos, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hhalf
  have h1 : 2 * (C * Λ₁ ^ 2 * Cg) ≤ C * Λ₁ ^ 2 * Cg * p := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C * Λ₁ ^ 2 * Cg)
    linarith only [this]
  have h2 : (1 - ε / (8 * R)) * deriv L K * Real.sqrt γ * N * p =
      (1 - ε / (8 * R)) * (K * deriv L K) * N := by
    rw [← hpg]; ring
  have h3 : Real.log 3 * ((1 - ε) * strainProfile cstar ρ hρ K * s) = (1 - ε) * LL K * s := by
    simp only [hLL]; ring
  rw [h2, h3]
  simp only [ΛMax]
  linarith only [hexp, h1]

end QuenchedIntermittency.OrderLowerBlock
