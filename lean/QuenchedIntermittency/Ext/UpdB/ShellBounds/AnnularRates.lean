module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.Upd.Annulus.Estimates
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.Upd.Bounded.CellMoment
import QuenchedIntermittency.Ext.Upd.Bounded.InteriorMoment
import QuenchedIntermittency.Ext.Upd.Bounded.Rate
import QuenchedIntermittency.Ext.Upd.Bounded.Samples
import QuenchedIntermittency.Ext.Upd.Bounded.StructureBound

/-! # Structure function rates from an annular tail

The common part of Steps A6 and C3 of `sections/13-bshells.tex` (lines 114–122 and 299–300): for a class `S`
of bounded shells, an exponential tail of the annular error replaces Lemma 10.6(i) in the proof of Theorem
3.11. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- A rate linear in `K ≤ γ^{-1/2}` is at most `η / γ` for small `γ`. -/
theorem linear_rate_le_div {x K γ η : ℝ} (hx : 0 ≤ x) (hγ : 0 < γ) (hK : K ≤ γ ^ (-(1 / 2 : ℝ)))
    (h : x * Real.sqrt γ ≤ η) : x * K ≤ η / γ := by
  have hg := Real.sqrt_pos.2 hγ
  rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ hg] at hK
  rw [le_div_iff₀ hγ]
  calc
    _ = x * Real.sqrt γ * (K * Real.sqrt γ) := by
      conv_lhs => rw [← Real.mul_self_sqrt hγ.le]
      ring
    _ ≤ x * Real.sqrt γ * 1 := by gcongr
    _ ≤ η := by rwa [mul_one]

/-- Let every shell in the class `S` be bounded with constant `M₀`. If for `p = Λ γ^{-1/2}` and
`C₉ (1+M₀) L ≤ K ≤ ε γ^{-1/2}` the annular error satisfies `P[W_i > K √γ] ≤ 2 B e^{-2AΛK/ε}`, then the
samples are integrable and the upper rates are at most `C (1+M₀) Λ L`. The constant `A` depends only on
`d, c*`, and `C` only on `d, c*, B, C₉`. -/
theorem shell_rates_of_annular_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ A : ℝ, 0 < A ∧ ∀ B C₉ : ℝ, 1 ≤ B → 0 < C₉ → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ L : ℝ, 1 ≤ L →
    ∀ S : ShellField d → Prop, (∀ j, S j → IsBoundedShell j M0) → ∀ γ₁ : ℝ, 0 < γ₁ →
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ᵐ ω ∂M.P.toMeasure, S (ω 0)) →
      ∀ (i : ℤ) (K : ℝ), C₉ * ((1 + M0) * L) ≤ K → K ≤ ε * γ ^ (-(1 / 2 : ℝ)) →
        M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M i 0 ω} ≤
          ENNReal.ofReal (2 * B * Real.exp (-(2 * (A * Λ * K) / ε)))) →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, S (ω 0)) →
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
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M0) * Λ * L : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M0) * Λ * L : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  obtain ⟨_, _, _, _, _, _, ε₁, _, C₁₀, _, _, c₇, _, _, _, _, _, _, _, _, _, _, hε₁, hε₁₁, _,
    hC₁₀, _, _, _, _, hc₇, hc₇₁, _, hann⟩ := cell_and_annulus_estimates d hd cstar hcstar
  obtain ⟨A, hA, hrate⟩ := upperLogRates_le_of_interior d hd cstar hcstar
  refine ⟨A, hA, fun B C₉ hB hC₉ ↦ ?_⟩
  let b := max B C₁₀
  have hb : 1 ≤ b := hB.trans (le_max_left _ _)
  have hlog : 0 ≤ Real.log (1 + 2 * b) := Real.log_nonneg (by linarith)
  obtain ⟨C, hC, hrate⟩ := hrate (A * C₉ + Real.log (1 + 2 * b)) (by positivity)
  refine ⟨C, hC, fun ε hε hε' M0 hM0 Λ hΛ L hL S hS γ₁ hγ₁ htail ↦ ?_⟩
  obtain ⟨g₁, hg₁, hg₁4, hrate⟩ := hrate M0 hM0 Λ hΛ L hL
  obtain ⟨g₂, hg₂, hann⟩ := hann M0 hM0
  let K₀ := C₉ * ((1 + M0) * L)
  have hK₀ : 0 < K₀ := by positivity
  have hs₁ : 0 < Real.sqrt ε₁ := Real.sqrt_pos.2 hε₁
  let δ := min (c₇ ^ 2 * Real.sqrt ε₁ ^ 3 / (2 * (A * Λ))) (ε / K₀)
  have hδ : 0 < δ := by positivity
  have hγ₀ : 0 < min (min γA γ₁) (min (min g₁ g₂) (δ ^ 2)) := by positivity
  refine ⟨_, hγ₀, two_le_boundedShell_order hΛ hγ₀
    (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans hg₁4), ?_⟩
  intro γ hγ hle p M hM hrot hcls
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ : (γ ≤ γA ∧ γ ≤ γ₁) ∧ (γ ≤ g₁ ∧ γ ≤ g₂) ∧ γ ≤ δ ^ 2 := by
    simpa only [le_min_iff] using hle
  have hbd := hcls.mono fun ω hω ↦ hS _ hω
  have hg : Real.sqrt γ ≤ δ := (Real.sqrt_le_left hδ.le).2 h₅
  refine ⟨fun q hq N hN e' he ↦ ((hsamples γ hγ h₁ M hM hrot e' he q hq).2 N hN).1,
    fun q hq m n hmn e' he ↦ (hsamples γ hγ h₁ M hM hrot e' he q hq).1 m n hmn,
    hrate γ hγ h₃ M hM hrot hbd fun ν hν i ↦ ?_⟩
  let N : ABKModel d := { M with nu := ν, nu_pos := hν }
  obtain ⟨_, _, _, _, hW, _⟩ := hann γ hγ h₄ N hM hrot hbd
  have hmain := lintegral_exp_annular_le_of_tail hε₁ hε₁₁ hε hε' hb hc₇ hc₇₁
    (mul_pos hA (zero_lt_one.trans_le hΛ)) hK₀.le hγ
    ((le_div_iff₀' (by positivity)).1 (hg.trans (min_le_left _ _)))
    ((le_div_iff₀' hK₀).1 (hg.trans (min_le_right _ _))) M.P.toMeasure
    (fun ω ↦ (annulusError N i 0 ω).toReal) (measurable_annulusError N i 0).ennreal_toReal
    (fun K hK hK' ↦ (measure_mono (setOf_lt_toReal_subset _
      (mul_nonneg (hK₀.le.trans hK) (Real.sqrt_nonneg γ)))).trans
        ((htail γ hγ h₂ N hM hrot hcls i K hK hK').trans
          (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))))
    fun u hu ↦ (measure_mono (setOf_lt_toReal_subset _ (hε₁.le.trans hu))).trans
      (((hW i).2.1 u hu).trans (ENNReal.ofReal_le_ofReal (by gcongr <;> exact le_max_right _ _)))
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show A * Λ * K₀ = A * C₉ * ((1 + M0) * Λ * L) by dsimp only [K₀]; ring]
  refine const_mul_exp_le (by linarith) ?_
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hΛ) hL

end QuenchedIntermittency
