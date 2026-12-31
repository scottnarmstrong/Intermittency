module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.Upd.Bounded.CellMoment
import QuenchedIntermittency.Ext.Upd.Bounded.Samples
import QuenchedIntermittency.Ext.Upd.Bounded.StructureBound
import QuenchedIntermittency.Ext.Upd.Mixing.LogRates
import IntermittentField.Inviscid.Limit.Dict
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Theorem 3.11: the structure function rates of bounded shells

Taking the rate of (e.b.main) and passing to zero viscosity at fixed depth
(`sections/10-bounded.tex:157-161`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- A bound `C' e^{a N}` at every depth `N = k + 2 ≥ 4` gives the upper rate `a ≥ 0`. -/
private theorem upperLogRate_le_of_depth_bound {x : ℕ → ℝ≥0∞} {a C' : ℝ} (ha : 0 ≤ a) (hC' : 0 < C')
    (h : ∀ k : ℕ, 2 ≤ k → x k ≤ ENNReal.ofReal (C' * Real.exp (a * ((k : ℝ) + 2)))) :
    upperLogRate x ≤ (a : EReal) := by
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_three]
  refine qmix_upperLogRate_le_of_const_mul hC' (qmix_upperLogRate_le_of_exp
    (S := fun k ↦ ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3))))
    (Eventually.of_forall fun _ ↦ le_rfl)) ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  refine (h k hk).trans ?_
  rw [← ENNReal.ofReal_mul hC'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact le_mul_of_one_le_right (by positivity) hlog3

/-- The rates of a law whose interior factors are at most `exp(D (1+M₀) Λ L)` at every viscosity:
for `p = Λ γ^{-1/2}`, the upper rates of `𝒮_p(·;n)` and of `𝒮⁰_p` are at most `C (1+M₀) Λ L`. The
constant `A` depends only on `d, c*`, and `C` only on `d, c*, D`. -/
theorem upperLogRates_le_of_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
      ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ L : ℝ, 1 ≤ L → ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
        (∀ (ν : ℝ) (hν : 0 < ν) (i : ℤ),
          let W : (ℤ → ShellField d) → ℝ := fun ω ↦
            (annulusError { M with nu := ν, nu_pos := hν } i 0 ω).toReal
          ∫⁻ ω, ENNReal.ofReal (Real.exp (A * Λ * γ ^ (-(1 / 2 : ℝ)) *
            min (W ω) (Real.sqrt (W ω)))) ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (D * ((1 + M0) * Λ * L)))) →
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M0) * Λ * L : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M0) * Λ * L : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  obtain ⟨A, hA, hbound⟩ := structureFn_le_of_interior d hd cstar hcstar
  refine ⟨A, hA, fun D hD ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound D hD
  refine ⟨C, hC, fun M0 hM0 Λ hΛ L hL ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hγ₁4, hbound⟩ := hbound M0 hM0 Λ hΛ L hL
  refine ⟨min γA γ₁, lt_min hγA hγ₁, (min_le_right _ _).trans hγ₁4, fun γ hγ hle ↦ ?_⟩
  obtain ⟨C', hC', hbound⟩ := hbound γ hγ (hle.trans (min_le_right _ _))
  intro p M hM hrot hbd hint
  have ha : 0 ≤ C * (1 + M0) * Λ * L := by positivity
  refine ⟨fun n e' he ↦ upperLogRate_le_of_depth_bound ha hC' fun k hk ↦ ?_,
    fun e' he ↦ upperLogRate_le_of_depth_bound ha hC' fun k hk ↦ ?_⟩
  · have h := hbound M hM hrot hbd (hint M.nu M.nu_pos) e' he n (n + 2 + k) (by omega)
    rwa [show ((n + 2 + (k : ℤ) - n : ℤ) : ℝ) = (k : ℝ) + 2 by push_cast; ring] at h
  · have hp : 2 ≤ p := two_le_boundedShell_order hΛ hγ ((hle.trans (min_le_right _ _)).trans hγ₁4)
    have hlim := ((hsamples γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he p hp).2
      ((k : ℤ) + 2) (by omega)).2
    have := ivlim_neBot
    refine le_of_tendsto hlim (Eventually.of_forall fun ν ↦ ?_)
    have h := hbound { M with nu := ν.1, nu_pos := ν.2 } hM hrot hbd (hint ν.1 ν.2) e' he
      (-((k : ℤ) + 2)) 0 (by omega)
    rwa [show ((0 - -((k : ℤ) + 2) : ℤ) : ℝ) = (k : ℝ) + 2 by push_cast; ring] at h

/-- Theorem 3.11 (bounded shells, `01-statements.tex:257–262`). `C` depends only on `d, c*` (before
`M₀`); `γ₀` on `d, c*, M₀, Λ`, with `Λ γ₀^{−1/2} ≥ 2`. The common bound `γ₀ ≤ γA` places the
estimate on a range where, for every order `p ≥ 2` and unit `e'`, the cell-moment samples of
`𝒮_p(m;n)` (every `ν > 0`) and of `𝒮⁰_p(N)` are integrable, and `𝒮_p(0;−N) → 𝒮⁰_p(N)` as `ν ↓ 0` at
fixed depth (the `Lᵖ` passage of `10-bounded.tex:161`). For `γ ≤ γ₀`, `p = Λ γ^{−1/2}` and every law
whose shell `𝐣₀` almost surely satisfies `|𝐣₀| + |∇𝐣₀| + |∇²𝐣₀| ≤ M₀` on `ℝ^d`: for every `ν > 0`,
`n` and unit `e'` (no molecular condition),
`limsup_m log₃ 𝒮_p(m;n)/(m − n) ≤ C(1 + M₀) Λ log(2 + Λ)`, and
`limsup_N N⁻¹ log₃ 𝒮⁰_p(N) ≤ C(1 + M₀) Λ log(2 + Λ)`. The parameter `κ` does not enter. -/
theorem bounded_shells_rate_lib (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA C : ℝ, 0 < γA ∧ 0 < C ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      (∀ (m n : ℤ) (hmn : n + 2 ≤ m),
        Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p)
          M.P.toMeasure) ∧
      ∀ (N : ℤ) (hN : 2 ≤ N),
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
          M.P.toMeasure ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-N) (by omega))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (inviscidStructureFn M e' p N hN))) ∧
    ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γA ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M0) * Λ * Real.log (2 + Λ) : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M0) * Λ * Real.log (2 + Λ) : ℝ) : EReal) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  obtain ⟨A, hA, hrate⟩ := upperLogRates_le_of_interior d hd cstar hcstar
  obtain ⟨D, hD, hint⟩ := bounded_shell_interior_moment_le d hd cstar hcstar hA
  obtain ⟨C, hC, hrate⟩ := hrate D hD
  refine ⟨γA, C, hγA, hC, hsamples, fun M0 hM0 Λ hΛ ↦ ?_⟩
  obtain ⟨g₁, hg₁, hg₁4, hrate⟩ := hrate M0 hM0 Λ hΛ _ (one_le_log_two_add hΛ)
  obtain ⟨g₂, hg₂, hint⟩ := hint M0 hM0 Λ hΛ
  have hγ₀ : 0 < min γA (min g₁ g₂) := lt_min hγA (lt_min hg₁ hg₂)
  have h₁ : min γA (min g₁ g₂) ≤ g₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : min γA (min g₁ g₂) ≤ g₂ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨_, hγ₀, min_le_left _ _, two_le_boundedShell_order hΛ hγ₀ (h₁.trans hg₁4),
    fun γ hγ hle M hM hrot hbd ↦ hrate γ hγ (hle.trans h₁) M hM hrot hbd fun ν hν ↦
      hint γ hγ (hle.trans h₂) { M with nu := ν, nu_pos := hν } hM hrot hbd⟩

end QuenchedIntermittency
