module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MatrixChaos.Frozen.Defs.frobNorm
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import IntermittentField.Exponents.Quenched.Prob
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Growth.Directions.Inviscid
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.EnergyLimit.Limit
import ScalarMultifractal.Pressure.Exponent.StructureFn

/-!
# Almost sure upper bounds at one order

Step 2 of the proof of Theorem 3.6(b) of *The multifractal structure* (`sections/06-pressure.tex:166`): the annealed
exponents of `⨍ |𝔹_Q|_F^p` and `⨍ (tr 𝕐_Q)^{p/2}` over the cells of `A_*`, Markov's inequality with the factor
`3^{εN}` and the Borel–Cantelli lemma. The cells of a smaller cube are a subfamily of those of `A_*`, with a number
smaller by a fixed factor (`powerAvg_le_of_subset`, `PowerAverage.lean`), so no further mean is needed.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Almost

/-- An upper bound for the logarithmic rate is an exponential bound. -/
private theorem le_of_logRate_lt {S : ℝ≥0∞} {N y : ℝ} (hN : 0 < N)
    (h : ENNReal.log S * (((N * Real.log 3)⁻¹ : ℝ) : EReal) < (y : EReal)) :
    S ≤ ENNReal.ofReal ((3 : ℝ) ^ (N * y)) := by
  rcases eq_or_ne S 0 with rfl | h0
  · exact zero_le
  have hc : (0 : EReal) < ((N * Real.log 3)⁻¹ : ℝ) := by
    exact_mod_cast inv_pos.2 (mul_pos hN (Real.log_pos (by norm_num)))
  rcases eq_or_ne S ⊤ with rfl | htop
  · rw [ENNReal.log_top, EReal.top_mul_of_pos hc] at h
    exact absurd h not_top_lt
  rw [Common.qicommon_logRate_eq (pos_iff_ne_zero.2 h0) (lt_top_iff_ne_top.2 htop), EReal.coe_lt_coe_iff,
    div_lt_iff₀' hN, Real.logb_lt_iff_lt_rpow (by norm_num) (ENNReal.toReal_pos h0 htop)] at h
  exact (ENNReal.le_ofReal_iff_toReal_le htop (by positivity)).2 h.le

/-- **Markov and Borel–Cantelli.** If the means of `X_N` have the exponent `x`, then almost surely
`X_N ≤ 3^{(x+ε)N}` for every `ε > 0` and all large `N`. -/
private theorem ae_eventually_le_of_logRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : ℕ → Ω → ℝ≥0∞} {x : ℝ}
    (hfin : ∀ N ω, X N ω ≠ ⊤) (hX : ∀ k, AEMeasurable (X (k + 2)) P)
    (h : Tendsto (fun k : ℕ ↦ ENNReal.log (∫⁻ ω, X (k + 2) ω ∂P) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, X N ω ≤ ENNReal.ofReal ((3 : ℝ) ^ ((x + ε) * N)) := by
  have hshift {p : ℕ → Prop} (hp : ∀ᶠ k in atTop, p (k + 2)) : ∀ᶠ N in atTop, p N := by
    rw [← map_add_atTop_eq_nat 2]
    exact hp
  have key (m : ℕ) := quenched_ae_eventually_le P (X := fun N ω ↦ (X N ω).toReal)
    (hshift (.of_forall fun k ↦ (hX k).ennreal_toReal)) x
    (Nat.one_div_pos_of_nat (α := ℝ) (n := m)) (hshift ((h.eventually (gt_mem_nhds
      (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right x (half_pos (Nat.one_div_pos_of_nat (n := m))))))).mono
      fun k hk ↦ by
        simp only [ENNReal.ofReal_toReal (hfin _ _)]
        push_cast
        exact le_of_logRate_lt (by positivity) hk))
  filter_upwards [ae_all_iff.2 key] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with N hN
  refine (ENNReal.le_ofReal_iff_toReal_le (hfin N ω) (by positivity)).2
    (hN.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
  rw [mul_comm]
  gcongr

/-- **Almost sure upper bounds** (Theorem 3.6(b), Step 2) at one order `p ∈ [1, P]` with the exponent `x`: for every
`ε > 0` and all large `N`, `⨍_{A_*} |𝔹_Q|_F^p ≤ 3^{(x+ε)N}` and `⨍_{A_*} (tr 𝕐_Q)^{p/2} ≤ 3^{(x-γp/2+ε)N}`. The first
bounds the averages of `|𝔹_Q ξ|^p`, the second those of `(ξ·𝕐_Q ξ)^{p/2}`, for all slopes `ξ` at once. -/
theorem exists_ae_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ p : ℝ, ∀ hp : 1 < p, p ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ x : ℝ,
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 x) →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ p) ≤
              ENNReal.ofReal ((3 : ℝ) ^ ((x + ε) * N)) ∧
          ∀ h : -(N : ℤ) ≤ -2,
            cellDensityAvg (energyCellMass none (μ ω)) (p / 2) (by linarith) 0 (-2) (-(N : ℤ)) h ≤
              ENNReal.ofReal ((3 : ℝ) ^ ((x - γ * (p / 2) + ε) * N)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, H₁⟩ := Exponent.exists_tendsto_logb_directions d hd cstar hcstar P
  obtain ⟨γ₂, h₂, H₂⟩ := Growth.exists_inviscidStructureFn_directions d hd cstar hcstar P
  obtain ⟨γ₃, h₃, H₃⟩ := EnergyLimit.energy_tendsto_of_exponent d hd cstar hcstar P
  obtain ⟨γ₄, h₄, H₄⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, fun γ hγ hle M hM hrot μ hμ p hp hpP e' he x hx ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  have hD (k : ℕ) := H₂ γ hγ hle₂ M hM hrot p hp.le hpP e' he ((k : ℤ) + 2) (by omega)
  have hS (k : ℕ) := ((H₄ γ hγ hle₄ M hM hrot e' he p (by linarith)).2 ((k : ℤ) + 2) (by omega)).2
  have hq : 0 < p / 2 := by linarith
  -- the Frobenius norm
  have hB := ae_eventually_le_of_logRate M.P.toMeasure (x := x)
    (X := fun N ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
      frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ p))
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun k ↦ by push_cast; exact (hD k).2.2.1) (by
      push_cast
      exact Common.qicommon_tendsto_logRate
        (.of_forall fun k ↦ ⟨(hS k).1.trans_le (hD k).2.2.2.2.2.1, (hD k).2.2.2.1⟩)
        (H₁ γ hγ hle₁ M hM hrot p hp.le hpP e' he x hx).2)
  -- the trace
  let E (N : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ := if h : -(N : ℤ) ≤ -2 then
    cellDensityAvg (energyCellMass none (μ ω)) (p / 2) hq 0 (-2) (-(N : ℤ)) h else 0
  have hEN {N : ℕ} (h : -(N : ℤ) ≤ -2) (ω) :
      E N ω = cellDensityAvg (energyCellMass none (μ ω)) (p / 2) hq 0 (-2) (-(N : ℤ)) h := dite_eq_left h
  have hEk (k : ℕ) (ω) : E (k + 2) ω = cellDensityAvg (energyCellMass none (μ ω)) (p / 2) hq 0 (-2)
      (-((k : ℤ) + 2)) (by omega) := by
    rw [hEN (by push_cast; omega)]
    congr 1
  have hY := ae_eventually_le_of_logRate M.P.toMeasure (x := x - γ * (p / 2)) (X := E)
    (fun N ω ↦ by
      by_cases h : -(N : ℤ) ≤ -2
      · rw [hEN h]
        refine (ENNReal.div_lt_top (ENNReal.sum_ne_top.2 fun Q hQ ↦ ?_)
          (by exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos.ne')).ne
        refine ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.div_lt_top ENNReal.ofReal_ne_top ?_).ne
        obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hQ
        exact (volume_cube_pos _ _).ne'
      · exact (dite_eq_right h).trans_ne ENNReal.zero_ne_top)
    (fun k ↦ by
      simp only [funext (hEk k)]
      exact (Energy.lintegral_cellDensityAvg hμ.2.1 M.P.toMeasure none hq _ (by omega)).1.aemeasurable)
    (by
      simp only [hEk]
      exact (H₃ γ hγ hle₃ M hM hrot μ hμ p hp p ⟨le_rfl, hpP⟩ e' he x hx).1)
  filter_upwards [hB, hY] with ω h1 h2 ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with N h1 h2
  exact ⟨h1, fun h ↦ (hEN h ω).symm.trans_le h2⟩

end ScalarMultifractal.Pressure.Almost
