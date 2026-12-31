module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Ext.Upd.Bounded.Samples
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ExampleRate
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelLaw
import QuenchedIntermittency.Separation.Upper.Positive
import QuenchedIntermittency.Separation.Upper.Zero
import QuenchedIntermittency.Zero.Limits.Lower

/-! # The example with bounded Laplacian shells

Theorem `t.bs.laplace`(b) of *Quenched intermittency* (`sections/13-bshells.tex:124-163`). The amplitude `K`
of the shot noise is chosen so large that the rate `a = c K / (D log 3)` of the structure functions exceeds
the constant `C_reg` of the almost sure upper bound for the spatial averages. At zero viscosity the
finite-depth bound passes to the limit `ν ↓ 0` at fixed depth. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- Theorem 3.22(b) (`01-statements.tex:411-414`). There is `c_max ∈ (0, 3/2]`, depending only on `d`, such
that for `c* ≤ c_max` there are `C_reg ≥ 1`, a law of the shell `ρ` with bounded Laplacian shells and numbers
`M₂, b, a > C_reg, Λ_* ≥ 2` with `(a - C_reg) Λ_* > b`, all chosen before `κ` and the molecular cap. For small
`γ` and every model with shell-zero law `ρ` the cell moments are integrable, the lower rates of the structure
functions of order `r ≥ 2` are at least `a √γ r - b`, and almost surely they exceed the upper rates of all
spatial averages of order `r ≥ Λ_* γ^{-1/2}`. -/
theorem laplacian_shells_growth (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ cmax : ℝ, 0 < cmax ∧ cmax ≤ 3 / 2 ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ cmax →
    ∃ Creg : ℝ, 1 ≤ Creg ∧
    ∃ (ρ : ProbabilityMeasure (ShellField d)) (M2 b a Λs : ℝ), 0 < M2 ∧ Creg < a ∧ 2 ≤ Λs ∧
      b < (a - Creg) * Λs ∧ IsShellLaw cstar ρ ∧ (∀ᵐ j ∂ρ.toMeasure, IsLaplacianShell j M2) ∧
    ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ cap : ℝ, 1 ≤ cap →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Cmol : ℝ, 0 ≤ Cmol → Cmol ≤ cap → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (p : ℝ), 2 ≤ p → ∀ (m n : ℤ) (hmn : n + 2 ≤ m) (e' : Vec d),
        Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ r : ℝ, 2 ≤ r → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Real.sqrt γ * r - b : ℝ) : EReal) ≤
          lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega))) ∧
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
        ∀ r : ℝ, 2 ≤ r → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Real.sqrt γ * r - b : ℝ) : EReal) ≤
          lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ r : ℝ, Λs * γ ^ (-(1 / 2 : ℝ)) ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) <
          lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ,
        molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
        ∀ r : ℝ, Λs * γ ^ (-(1 / 2 : ℝ)) ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) <
          lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cmax, hcmax, hcmax', hlaw⟩ := ShellGrowth.exists_shellLaw d hd
  refine ⟨cmax, hcmax, hcmax', fun cstar hc hcle ↦ ?_⟩
  have hcstar : 0 < cstar ∧ cstar ≤ 3 / 2 := ⟨hc, hcle.trans hcmax'⟩
  obtain ⟨Cpos, γp, hCpos, hγp, -, hUpper⟩ := Separation.qisepUp_positive d hd cstar hcstar
  obtain ⟨Czero, -, hZero⟩ := Separation.qisepUp_zero d hd cstar hcstar
  let Creg := max Cpos Czero
  obtain ⟨γz, hγz, hUpperZero⟩ := hZero Creg (le_max_right _ _)
  obtain ⟨γs, hγs, hSamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  obtain ⟨c, D, Kmin, hc₀, hD, -, hrate⟩ := ShellGrowth.eventually_structureFn_ge d hd hcstar
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨A, amp, lam₂, M2, -, hK, hlam0, hlam, hM2, hρ, hLap⟩ :=
    hlaw cstar hc hcle (max Kmin ((Creg + 1) * (D * Real.log 3) / c))
  obtain ⟨b, hrate⟩ := hrate A amp lam₂ ((le_max_left _ _).trans hK) hlam0 hlam
  let a : ℝ := c * (A * amp) / (D * Real.log 3)
  have ha : Creg + 1 ≤ a := by
    have h := (div_le_iff₀ hc₀).1 ((le_max_right _ _).trans hK)
    exact (le_div_iff₀ (mul_pos hD hlog)).2 (h.trans_eq (mul_comm _ _))
  let Λs : ℝ := max 2 (|b| + 1)
  have hΛ : 2 ≤ Λs := le_max_left _ _
  have hgap : b < (a - Creg) * Λs := by
    have h1 : |b| + 1 ≤ Λs := le_max_right _ _
    have h2 : Λs ≤ (a - Creg) * Λs :=
      le_mul_of_one_le_left (by linarith only [hΛ]) (by linarith only [ha])
    linarith only [h1, h2, le_abs_self b]
  refine ⟨Creg, hCpos.trans (le_max_left _ _), ShellGrowth.bumpLaw d A amp lam₂, M2, b, a, Λs, hM2,
    by linarith only [ha], hΛ, hgap, hρ, hLap, fun κ hκ hκ' cap hcap ↦ ?_⟩
  have hcap0 : 0 < cap := zero_lt_one.trans_le hcap
  obtain ⟨γK, hγK, hγK', hrate⟩ := hrate cap hcap0.le κ ⟨hκ, hκ'⟩
  obtain ⟨γb, hγb, -, hBlock⟩ := exconv_blockLength_threshold hκ 1 (c := 1) one_pos
  refine ⟨min γK (min γb (min γp (min γz γs))),
    lt_min hγK (lt_min hγb (lt_min hγp (lt_min hγz hγs))), fun Cmol _ hCmol γ hγ hγle M hM hrot hMρ ↦ ?_⟩
  simp only [le_min_iff] at hγle
  obtain ⟨hγ1, hγ2, hγ3, hγ4, hγ5⟩ := hγle
  have hh : (0 : ℝ) < blockLength κ γ := zero_lt_one.trans_le (hBlock γ hγ hγ2).1
  have hsamples := hSamples γ hγ hγ5 M hM hrot
  -- positive viscosity
  have hpos (n : ℤ) (hn : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ)) (r : ℝ)
      (hr : 2 ≤ r) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :
      ((a * √γ * r - b : ℝ) : EReal) ≤
        lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega)) :=
    Common.qicommon_liminf_logRate_ge fun ε hε ↦ (hrate γ hγ hγ1 r hr ε hε).mono fun _ hk ↦
      hk M hM hrot hMρ n (hn.trans (div_le_div_of_nonneg_right hCmol hh.le)) e' he'
  -- zero viscosity
  have hzero (r : ℝ) (hr : 2 ≤ r) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :
      ((a * √γ * r - b : ℝ) : EReal) ≤
        lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega)) := by
    refine Common.qicommon_liminf_logRate_ge fun ε hε ↦ (hrate γ hγ hγ1 r hr ε hε).mono fun k hk ↦ ?_
    have := ivlim_neBot
    refine ge_of_tendsto ((hsamples e' he' r hr).2 ((k : ℤ) + 2) (by omega)).2 ?_
    filter_upwards [(Zero.qizero_tendsto_molecularRatio γ cstar (-((k : ℤ) + 2) + 2)).eventually_lt_const
      (div_pos hcap0 hh)] with ν hν
    have h := hk { M with nu := ν.1, nu_pos := ν.2 } hM hrot hMρ (-((k : ℤ) + 2)) hν.le e' he'
    have hm : -((k : ℤ) + 2) + 2 + k = 0 := by ring
    simpa only [hm] using h
  -- the comparison of the two rates
  have hlt {r : ℝ} (hr : Λs * γ ^ (-(1 / 2 : ℝ)) ≤ r) :
      2 ≤ r ∧ Creg * √γ * r < a * √γ * r - b := by
    have hs : 0 < √γ := Real.sqrt_pos.2 hγ
    have hs1 : √γ ≤ 1 := Real.sqrt_le_one.2 (hγ1.trans (hγK'.trans (by norm_num)))
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ hs] at hr
    have hr0 : 0 < r := pos_of_mul_pos_left ((zero_lt_two.trans_le hΛ).trans_le hr) hs.le
    have h1 : (a - Creg) * Λs ≤ (a - Creg) * (r * √γ) :=
      mul_le_mul_of_nonneg_left hr (by linarith only [ha])
    refine ⟨hΛ.trans (hr.trans (mul_le_of_le_one_right hr0.le hs1)), ?_⟩
    linarith only [h1, hgap]
  refine ⟨fun p hp N hN e' he' ↦ ((hsamples e' he' p hp).2 N hN).1,
    fun p hp m n hmn e' he' ↦ (hsamples e' he' p hp).1 m n hmn, hzero, hpos, ?_, ?_⟩
  · filter_upwards [hUpperZero γ hγ hγ4 M hM hrot] with ω hω r hr ξ e' hξ he'
    obtain ⟨hr2, hr3⟩ := hlt hr
    exact ((hω ξ hξ r (by linarith only [hr2])).trans_lt (EReal.coe_lt_coe_iff.2 hr3)).trans_le
      (hzero r hr2 e' he')
  · filter_upwards [hUpper γ hγ hγ3 M hM hrot] with ω hω n hn r hr ξ e' hξ he'
    obtain ⟨hr2, hr3⟩ := hlt hr
    have hr0 : 0 < r := by linarith only [hr2]
    have h1 : Cpos * √γ * r ≤ Creg * √γ * r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hr0.le
    exact ((hω n ξ hξ r hr0).trans_lt (EReal.coe_lt_coe_iff.2 (h1.trans_lt hr3))).trans_le
      (hpos n hn r hr2 e' he')

end QuenchedIntermittency
