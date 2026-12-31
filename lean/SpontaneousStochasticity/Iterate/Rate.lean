module

public import SpontaneousStochasticity.Interfaces.Iterate
public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.Iterate.BlockCount
import SpontaneousStochasticity.Iterate.DiffusivityRatio
import SpontaneousStochasticity.Iterate.PairingBase
import SpontaneousStochasticity.Iterate.SensitivityBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The uniform rate for viscosity sensitivity and the local pairing -/

public section

namespace SpontaneousStochasticity.Iterate

open Interfaces.Contract MeasureTheory ABKHomogenization
open scoped ENNReal

private theorem rate_ratio_power {ν s C T k : ℝ} (hν : 0 < ν) (hs : 0 < s) (hC : 0 < C)
    (hT : 0 < T) (hk : 0 ≤ k) (hr : s / ν ≤ C * T) :
    T ^ (-k) ≤ C ^ k * (ν / s) ^ k := by
  have hh : T⁻¹ ≤ C * (ν / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs, inv_mul_eq_div, div_le_iff₀ hT]
    have h := (div_le_iff₀ hν).mp hr
    convert h using 1
    ring
  rw [Real.rpow_neg hT.le, ← Real.inv_rpow hT.le,
    ← Real.mul_rpow hC.le (div_nonneg hν.le hs.le)]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hT.le) hh hk

private theorem rate_blockWidth_pos {cb γ : ℝ} (hcb : 0 < cb) (hγ : 0 < γ) {h : ℤ}
    (hh : cb * (Real.sqrt γ)⁻¹ ≤ (h : ℝ)) : 0 < h := by
  have hh' : 0 < (h : ℝ) := (mul_pos hcb (inv_pos.mpr (Real.sqrt_pos.2 hγ))).trans_le hh
  exact_mod_cast hh'

/-- The complete-block iteration with the activation-scale comparison.
Conditional on `e.fixed.cutoff.ellipticity` and `p.contraction`. -/
theorem rateIterateStmt_cond (h_fixed : Interfaces.Fixed.fixedCutoffEllipticityStmt)
    (h_contract : contractionStmt) : Interfaces.Iterate.rateIterateStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro Creg hreg
  obtain ⟨cb, γc, hcb, hcb₁, hγc, hγc', htup⟩ := h_contract d cstar hcstar hd Creg hreg
  obtain ⟨_, _, γreg, _, _, hCreg₀, hγreg, _, hβreg, _⟩ := hreg
  obtain ⟨γr, Cr, hγr, _, hCr, hratio⟩ := rate_effectiveDiffusivity_ratio d cstar hcstar
  obtain ⟨C₀, γb, hC₀, hγb, _, hpair⟩ := rate_pairingBase_cond h_fixed d cstar hcstar
  let γ₀ := min (min γc γr) (min γb (min γreg (C₀⁻¹ ^ 2)))
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have hγ₀c : γ₀ ≤ γc := (min_le_left _ _).trans (min_le_left _ _)
  have hγ₀r : γ₀ ≤ γr := (min_le_left _ _).trans (min_le_right _ _)
  have hγ₀b : γ₀ ≤ γb := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₀reg : γ₀ ≤ γreg := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₀C : γ₀ ≤ C₀⁻¹ ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let κ := cb / Real.log 3
  have hlog : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hκ : 0 < κ := div_pos hcb (zero_lt_one.trans hlog)
  have hκ₁ : κ < 1 := (div_lt_one (zero_lt_one.trans hlog)).2 (hcb₁.trans_lt hlog)
  refine ⟨cb, 2 * Real.exp cb * Cr ^ κ, γ₀, hcb, hcb₁, by positivity, hγ₀,
    hγ₀c.trans hγc', hκ, hκ₁, ?_⟩
  intro γ hγ hγle
  obtain ⟨h, w, htuple⟩ := htup γ hγ (hγle.trans hγ₀c)
  refine ⟨h, w, htuple, ?_⟩
  intro P hP ν m a N V b q
  obtain ⟨hh₀, hh₁, _, hw₁, hstep⟩ := htuple
  have hh := rate_blockWidth_pos hcb hγ hh₀
  let g := Real.sqrt γ
  have hg : 0 < g := Real.sqrt_pos.2 hγ
  have hγ32 := hγle.trans (hγ₀c.trans hγc')
  have hg₁ : g ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by linarith only [hγ32]⟩
  have hβ₀ : 0 ≤ Creg * g := mul_nonneg (zero_le_one.trans hCreg₀) hg.le
  have hβ : Creg * g ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hγle.trans hγ₀reg))
      (zero_le_one.trans hCreg₀)).trans hβreg
  have hgC : g * C₀ ≤ 1 := by
    have hg' := Real.sqrt_le_sqrt (hγle.trans hγ₀C)
    rw [Real.sqrt_sq (inv_nonneg.mpr hC₀.le)] at hg'
    exact (le_div_iff₀ hC₀).mp (by simpa only [one_div] using hg')
  let m₀ := m - h * N
  let E (j : ℤ) := ENNReal.ofReal (cutoffSensitivity P hP j ν) +
    ENNReal.ofReal w * Pairing.localPairingFourthMoment hP Creg j ν
  let δ : ℝ := 1 - cb * g
  have hδ : 0 ≤ δ := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hcb₁ hg.le).trans (by simpa only [one_mul] using hg₁))
  have hstart : E m₀ ≤ ENNReal.ofReal 2 := by
    have h₁ := ENNReal.ofReal_le_ofReal (cutoffSensitivity_le_one hP m₀ ν)
    have h₂ := hpair γ hγ (hγle.trans hγ₀b) P hP Creg hβ₀ hβ ν m₀
    calc
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal g * ENNReal.ofReal C₀ :=
        add_le_add h₁ (mul_le_mul' (ENNReal.ofReal_le_ofReal hw₁) h₂)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hg.le hC₀.le)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hgC])
  have hcount : 0 ≤ N ∧ (0 < N → a ≤ m₀) := rate_completeBlocks (a := a) (m := m) hh
  obtain ⟨hN, hactive⟩ := hcount
  refine ⟨?_, rate_block_decay hγ hγ32 hcb hcb₁ hh hh₁ a m, ?_⟩
  · by_cases hz : N = 0
    · have hzero : m₀ = m := by dsimp only [m₀]; rw [hz, mul_zero, sub_zero]
      change E m ≤ ENNReal.ofReal (2 * δ ^ N)
      rw [hz, zpow_zero, mul_one, ← hzero]
      exact hstart
    have ha := hactive (lt_of_le_of_ne hN (Ne.symm hz))
    have hblocks (n : ℕ) : E (m₀ + h * n) ≤ ENNReal.ofReal (2 * δ ^ n) := by
      induction n with
      | zero => simpa only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one] using hstart
      | succ n ih =>
        have haj : a ≤ m₀ + h * (n : ℤ) :=
          ha.trans (le_add_of_nonneg_right (mul_nonneg hh.le (Int.natCast_nonneg n)))
        have hrec : E (m₀ + h * n + h) ≤ ENNReal.ofReal δ * E (m₀ + h * n) := hstep P hP ν _ haj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine hrec.trans ((mul_le_mul' le_rfl ih).trans_eq ?_)
        rw [← ENNReal.ofReal_mul hδ, pow_succ]
        congr 1
        ring
    have hlast : m₀ + h * (N.toNat : ℤ) = m := by
      rw [Int.toNat_of_nonneg hN]
      exact sub_add_cancel m (h * N)
    change E m ≤ ENNReal.ofReal (2 * δ ^ N)
    calc
      _ ≤ ENNReal.ofReal (2 * δ ^ N.toNat) := by simpa only [hlast] using hblocks N.toNat
      _ = _ := by rw [← zpow_natCast, Int.toNat_of_nonneg hN]
  · let L : ℝ := (max (m - a) 0 : ℤ)
    let T := (3 : ℝ) ^ (γ * L)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
    have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
    have hr : s / ν.1 ≤ Cr * T := (hratio γ hγ (hγle.trans hγ₀r) P hP ν m).2
    have hpow := rate_ratio_power ν.2 hs hCr hT hκ.le hr
    have he : T ^ (-κ) = (3 : ℝ) ^ (-κ * γ * L) := by
      dsimp only [T]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    change 2 * Real.exp cb * (3 : ℝ) ^ (-κ * γ * L) ≤
      2 * Real.exp cb * Cr ^ κ * (ν.1 / s) ^ κ
    rw [← he, mul_assoc (2 * Real.exp cb) (Cr ^ κ)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The coupled power bound in the effective-diffusivity convention of §6.
Conditional on `e.fixed.cutoff.ellipticity` and `p.contraction`. -/
theorem rateSensitivityStmt_cond (h_fixed : Interfaces.Fixed.fixedCutoffEllipticityStmt)
    (h_contract : contractionStmt) : Interfaces.Iterate.rateSensitivityStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro Creg hreg
  obtain ⟨cb, C, γ₀, hcb, hcb₁, hC, hγ₀, hγ₀', hκ, _, hi⟩ :=
    rateIterateStmt_cond h_fixed h_contract d cstar hcstar hd Creg hreg
  let κ := cb / Real.log 3
  refine ⟨κ, cb⁻¹ * C, γ₀, hκ, mul_pos (inv_pos.mpr hcb) hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγle P hP m ν
  obtain ⟨h, w, ht, hbound⟩ := hi γ hγ hγle
  obtain ⟨h₁, h₂, h₃⟩ := hbound P hP ν m
  let g := Real.sqrt γ
  let v := ENNReal.ofReal (cutoffSensitivity P hP m ν)
  let ρ := Pairing.localPairingFourthMoment hP Creg m ν
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  have hb : v + ENNReal.ofReal w * ρ ≤ ENNReal.ofReal (C * (ν.1 / s) ^ κ) :=
    h₁.trans (ENNReal.ofReal_le_ofReal (h₂.trans h₃))
  have hinv : 0 ≤ cb⁻¹ := inv_nonneg.mpr hcb.le
  have hw : g ≤ cb⁻¹ * w := by
    rw [inv_mul_eq_div, le_div_iff₀ hcb, mul_comm g]
    exact ht.2.2.1
  have hcoef : 1 ≤ cb⁻¹ := by rw [← one_div, one_le_div hcb]; exact hcb₁
  calc
    v + ENNReal.ofReal g * ρ ≤ ENNReal.ofReal cb⁻¹ * v +
        (ENNReal.ofReal cb⁻¹ * ENNReal.ofReal w) * ρ := by
      apply add_le_add
      · have ho : ENNReal.ofReal 1 ≤ ENNReal.ofReal cb⁻¹ := ENNReal.ofReal_le_ofReal hcoef
        rw [ENNReal.ofReal_one] at ho
        simpa only [one_mul] using mul_le_mul' ho (le_refl v)
      · rw [← ENNReal.ofReal_mul hinv]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl
    _ = ENNReal.ofReal cb⁻¹ * (v + ENNReal.ofReal w * ρ) := by rw [mul_add, mul_assoc]
    _ ≤ ENNReal.ofReal (cb⁻¹ * C * (ν.1 / s) ^ κ) := by
      rw [mul_assoc, ENNReal.ofReal_mul hinv]
      exact mul_le_mul' le_rfl hb

/-- Proposition 2.5(i).
Conditional on `e.fixed.cutoff.ellipticity` and `p.contraction`. -/
theorem rateIStmt_cond (h_fixed : Interfaces.Fixed.fixedCutoffEllipticityStmt)
    (h_contract : contractionStmt) : Interfaces.Iterate.rateIStmt :=
  rateSensitivityStmt_cond h_fixed h_contract

/-- Choose the cutoff regularity constant and the power-bound constants
before the disorder, law, scale and viscosity, as in Proposition 2.5(i).
Conditional on `e.fixed.cutoff.ellipticity` and `p.contraction`. -/
theorem rate_coupled_power_cond (h_fixed : Interfaces.Fixed.fixedCutoffEllipticityStmt)
    (h_contract : contractionStmt) (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ Creg κ C γ₀ : ℝ, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg ∧
      0 < κ ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (cutoffSensitivity P hP m ν) +
            ENNReal.ofReal (Real.sqrt γ) * Pairing.localPairingFourthMoment hP Creg m ν ≤
              ENNReal.ofReal (C * ((ν : ℝ) / effectiveDiffusivity P hP m ν) ^ κ) := by
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨kC, C1, Creg, γreg, hkC, hC1, hCreg, hγreg, hγreg', hcap, hreg⟩ :=
    CutoffRegularity.cutoff_regularity d cstar hcstar
  have hCreg' : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg :=
    ⟨kC, C1, γreg, hkC, hC1, hCreg, hγreg, hγreg', hcap, hreg⟩
  obtain ⟨κ, C, γ₀, hκ, hC, hγ₀, hγ₀', hbound⟩ :=
    rateIStmt_cond h_fixed h_contract d cstar hd hcstar Creg hCreg'
  exact ⟨Creg, κ, C, γ₀, hCreg', hκ, hC, hγ₀, hγ₀', hbound⟩

end SpontaneousStochasticity.Iterate
