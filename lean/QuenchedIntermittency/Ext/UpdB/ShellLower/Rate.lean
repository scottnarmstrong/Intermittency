module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Ext.UpdB.ShellLower.Event
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.Upd.Bounded.Samples
import QuenchedIntermittency.Ext.UpdB.ShellLower.Growth
import QuenchedIntermittency.Ext.UpdB.ShellLower.Inviscid
import QuenchedIntermittency.Ext.UpdB.ShellLower.Moment
import QuenchedIntermittency.Zero.Limits.Lower

/-! # The lower rate at a fixed length `L`

Step D7 of Section 12 of *Quenched intermittency* (`sections/13-bshells.tex:288-291`): the rate (e.bsD.rate)
at positive and at zero viscosity, and the probability of growth at zero viscosity. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.ShellLower

/-- The right side of (e.bsD.rate), with `K = C₀ β² D₀^{-d}` and `x = p √γ`. -/
@[expose] noncomputable def growthRate (d : ℕ) (cg K : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  cg * L * x / Real.log 3 - K * ((3 : ℝ) ^ L) ^ d / Real.log 3 - d - 2 / Real.log 3

/-- The rate of the right side of (e.bsD.Sp) as the depth `N = k + 2` tends to infinity. -/
private theorem eventually_rpow_le {d : ℕ} (hd : 0 < d) (cg K γ p : ℝ) (L NL : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop,
      (3 : ℝ) ^ ((growthRate d cg K L (p * √γ) - ε) * ((k : ℝ) + 2)) ≤
        (3 : ℝ) ^ (-((d : ℝ) * ((k + 2 : ℕ) - 2))) * (4 * √(d : ℝ)) ^ (-p) *
          Real.exp (p * (cg * L * √γ * ((k + 2 : ℕ) - NL)) - growthCost d K L (k + 2)) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hW : 0 < 4 * √(d : ℝ) := by positivity
  have hscale : Tendsto (fun k : ℕ ↦ ε * Real.log 3 * ((k : ℝ) + 2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos hε hl)
  filter_upwards [hscale.eventually_ge_atTop (p * Real.log (4 * √(d : ℝ)) +
    p * (cg * L * √γ * NL) + K * ((3 : ℝ) ^ L) ^ d * (3 * L + 11) + 20 * L)] with k hk
  rw [Real.rpow_def_of_pos hW, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : Real.log 3 * ((growthRate d cg K L (p * √γ) - ε) * ((k : ℝ) + 2)) =
      (cg * L * (p * √γ) - K * ((3 : ℝ) ^ L) ^ d - d * Real.log 3 - 2) * ((k : ℝ) + 2) -
        ε * Real.log 3 * ((k : ℝ) + 2) := by
    rw [growthRate]
    field_simp
  have h2 : 0 ≤ (d : ℝ) * Real.log 3 := by positivity
  rw [h1, growthCost]
  push_cast
  linarith only [hk, h2]

/-- The model with the viscosity `ν` in place of its own. -/
private abbrev withNu {d : ℕ} (M : ABKModel d) (ν : {v : ℝ // 0 < v}) : ABKModel d :=
  { M with nu := ν.1, nu_pos := ν.2 }

/-- The bounds of one order at all depths `N ≥ N_L`, uniform in the viscosity. -/
private theorem eventually_structureFn_ge {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {M : ABKModel d} (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {cg K b : ℝ} {L NL : ℕ}
    (hP : ∀ (ν : {v : ℝ // 0 < v}) (n : ℤ) (N : ℕ), NL ≤ N → molecularRatio ν.1 γ cstar (n + 2) ≤ b →
      ENNReal.ofReal (Real.exp (-growthCost d K L N)) ≤
        M.P.toMeasure (growthEvent (withNu M ν) n N (growthThreshold cg γ L NL N)))
    {p : ℝ} (hp : 2 ≤ p) {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (ν : {v : ℝ // 0 < v}) (n : ℤ), molecularRatio ν.1 γ cstar (n + 2) ≤ b →
      ENNReal.ofReal ((3 : ℝ) ^ ((growthRate d cg K L (p * √γ) - ε) * ((k : ℝ) + 2))) ≤
        structureFn (withNu M ν) e' p (n + 2 + k) n (by omega) := by
  filter_upwards [eventually_ge_atTop NL, eventually_rpow_le (by omega : 0 < d) cg K γ p L NL hε]
    with k hk hrate ν n hn
  have hm : n + 2 + (k : ℤ) = n + (k + 2 : ℕ) := by push_cast; ring
  exact (ENNReal.ofReal_le_ofReal hrate).trans (structureFn_ge_growth (M := withNu M ν) hd hcstar hM
    hRot hm (by omega) hp e' he' (hP ν n (k + 2) (by omega) hn))

/-- The passage to zero viscosity at a fixed depth. -/
private theorem inviscidStructureFn_ge {d : ℕ} [NeZero d] {M : ABKModel d} {γ cstar b : ℝ}
    (hb : 0 < b) {e' : Vec d} {p : ℝ} {k : ℕ} {q : ENNReal}
    (hlim : Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      structureFn (withNu M ν) e' p 0 (-((k : ℤ) + 2)) (by omega)) (comap Subtype.val (𝓝[>] (0 : ℝ)))
        (𝓝 (inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))))
    (h : ∀ (ν : {v : ℝ // 0 < v}) (n : ℤ), molecularRatio ν.1 γ cstar (n + 2) ≤ b →
      q ≤ structureFn (withNu M ν) e' p (n + 2 + k) n (by omega)) :
    q ≤ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega) := by
  have := ivlim_neBot
  refine ge_of_tendsto hlim ((exjmain_eventually_molecular γ cstar (-((k : ℤ) + 2) + 2) hb).mono fun ν hν ↦ ?_)
  have hm : -((k : ℤ) + 2) + 2 + k = 0 := by ring
  simpa only [hm] using h ν (-((k : ℤ) + 2)) hν

/-- **The rate (e.bsD.rate)**, as an eventual bound at every rate below it. The constants `c_g`, `K`,
`L_min`, `c_w` depend only on `d`, `c_*` and `σ_*`. For every law with `σ₀² ≥ σ_*²` and every admissible
`L`: the growth event at zero viscosity has the probability of Step D6, and the structure functions of
order `p ≥ 2` are at least `3^{(R - ε) N}` at every large depth `N`, with `R` the right side of
(e.bsD.rate), at positive viscosity under the molecular condition and at zero viscosity. -/
theorem exists_growth_rate (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (σs : ℝ) (hσs : 0 < σs) :
    ∃ cg K : ℝ, 0 < cg ∧ 0 < K ∧ ∃ Lmin : ℕ, ∃ cw : ℝ, 0 < cw ∧ ∃ NL : ℕ → ℕ, (∀ L, 4 ≤ NL L) ∧
    ∀ κ : ℝ, 2 / 3 < κ → ∀ Cmol : ℝ, 1 ≤ Cmol → ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      σs ^ 2 ≤ integratedCovariance ρ hρ →
      ∀ L : ℕ, Lmin ≤ L → (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ →
      (∀ N : ℕ, NL L ≤ N → ENNReal.ofReal (Real.exp (-growthCost d K L N)) ≤
        M.P.toMeasure {ω | growthThreshold cg γ L (NL L) N ≤ Book.Ch02.vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt (-N) 0) (-N) ω) (basisVec 0))}) ∧
      ∀ p : ℝ, 2 ≤ p → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ ε : ℝ, 0 < ε →
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
        ∀ᶠ k : ℕ in atTop, ENNReal.ofReal
          ((3 : ℝ) ^ ((growthRate d cg K L (p * √γ) - ε) * ((k : ℝ) + 2))) ≤
            structureFn M e' p (n + 2 + k) n (by omega)) ∧
      ∀ᶠ k : ℕ in atTop, ENNReal.ofReal
        ((3 : ℝ) ^ ((growthRate d cg K L (p * √γ) - ε) * ((k : ℝ) + 2))) ≤
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega) := by
  obtain ⟨cg, K, hcg, hK, Lmin, cw, hcw, NL, hNL, hprob⟩ :=
    exists_prob_growth d hd cstar hcstar σs hσs
  obtain ⟨γa, hγa, hzero⟩ := exists_prob_inviscid_growth_ge d hd cstar hcstar
  obtain ⟨γs, hγs, hSamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  refine ⟨cg, K, hcg, hK, Lmin, cw, hcw, NL, hNL, fun κ hκ Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hγ₁', hprob⟩ := hprob κ hκ Cmol hCmol
  obtain ⟨γb, hγb, -, hBlock⟩ := exconv_blockLength_threshold hκ 1 (c := 1) one_pos
  refine ⟨min γ₁ (min γb (min γa γs)), lt_min hγ₁ (lt_min hγb (lt_min hγa hγs)),
    (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hγle M hM hRot ρ hρ hσ L hL hLγ
  simp only [le_min_iff] at hγle
  obtain ⟨hγ1, hγ2, hγ3, hγ4⟩ := hγle
  have hh : (0 : ℝ) < blockLength κ γ := zero_lt_one.trans_le (hBlock γ hγ hγ2).1
  have hb : 0 < Cmol / (blockLength κ γ : ℝ) := div_pos (zero_lt_one.trans_le hCmol) hh
  have hP (ν : {v : ℝ // 0 < v}) (n : ℤ) (N : ℕ) (hN : NL L ≤ N)
      (hn : molecularRatio ν.1 γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ)) :
      ENNReal.ofReal (Real.exp (-growthCost d K L N)) ≤
        M.P.toMeasure (growthEvent (withNu M ν) n N (growthThreshold cg γ L (NL L) N)) :=
    hprob γ hγ hγ1 (withNu M ν) hM hRot hσ L hL hLγ n N hN hn
  refine ⟨fun N hN ↦ hzero γ hγ hγ3 M hM hRot N (by have := hNL L; omega) _ _
    ((exjmain_eventually_molecular γ cstar (-N + 2) hb).mono fun ν hν ↦ hP ν (-N) N hN hν),
    fun p hp e' he' ε hε ↦ ?_⟩
  have hfin := eventually_structureFn_ge hd hcstar hM hRot hP hp he' hε
  exact ⟨fun n hn ↦ hfin.mono fun k hk ↦ hk ⟨M.nu, M.nu_pos⟩ n hn, hfin.mono fun k hk ↦
    inviscidStructureFn_ge hb ((hSamples γ hγ hγ4 M hM hRot e' he' p hp).2 ((k : ℤ) + 2) (by omega)).2
      hk⟩

end QuenchedIntermittency.ShellLower
