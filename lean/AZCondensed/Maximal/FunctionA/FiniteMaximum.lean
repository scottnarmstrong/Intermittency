module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.ladderScale
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.Basic.OrderRange
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Finiteness and attainment of the ladder maximum -/

public section

open MeasureTheory Homogenization Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology

namespace AZCondensed.Maximal

private theorem finite_maximum_order (C : ℝ) (hC : 0 < C) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 4 →
      ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        2 * p ≤ 1 / (C * Real.sqrt γ) := by
  have he : ∀ᶠ γ : ℝ in 𝓝[>] 0, (2 * C) ^ 2 ≤ (blockLength γ : ℝ) := by
    filter_upwards [tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero
      (by norm_num : (1 : ℝ) < 3)) (-(4 / 3) * (2 * C)^2)] with γ hγ
    calc
      (2 * C)^2 ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by linarith only [hγ]
      _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ (blockLength γ : ℝ) := Int.le_ceil _
  obtain ⟨γ₀, hγ₀, he⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp he
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hsmall hγ₄ p hp hpr
  have hs := Real.sqrt_pos.2 hγ
  have hh := he ⟨hγ, hsmall⟩
  have hhpos : 0 < (blockLength γ : ℝ) :=
    lt_of_lt_of_le (sq_pos_of_pos (by positivity : 0 < 2 * C)) hh
  have hr := (order_range_bounds hγ hγ₄ hp hpr).1
  have hsqrt := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * C)] at hsqrt
  rw [neg_div, Real.rpow_neg hhpos.le, ← Real.sqrt_eq_rpow] at hr
  have hprod : (p * Real.sqrt γ) * Real.sqrt (blockLength γ : ℝ) ≤ 1 :=
    (le_div_iff₀ (Real.sqrt_pos.2 hhpos)).1 (by simpa only [one_div] using hr)
  apply (le_div_iff₀ (mul_pos hC hs)).2
  calc
    2 * p * (C * Real.sqrt γ) = (p * Real.sqrt γ) * (2 * C) := by ring
    _ ≤ (p * Real.sqrt γ) * Real.sqrt (blockLength γ : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ 1 := hprod

private theorem finite_root_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ≥0∞} {D : Ω → ℝ} (hD : Measurable D)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hbound : ∀ᵐ ω ∂μ, R ω ≤ K * ENNReal.ofReal (D ω) ∧ 1 ≤ D ω)
    (hmoment : (∫⁻ ω, ENNReal.ofReal (D ω) ^ s ∂μ) ≤ 2) :
    (∫⁻ ω, R ω ^ r ∂μ) ^ (1 / r) < ⊤ := by
  apply (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / r)).2
  calc
    (∫⁻ ω, R ω ^ r ∂μ) ≤ ∫⁻ ω, K ^ r * ENNReal.ofReal (D ω) ^ s ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with ω hω
      calc
        _ ≤ (K * ENNReal.ofReal (D ω)) ^ r := ENNReal.rpow_le_rpow hω.1 hr.le
        _ = K ^ r * ENNReal.ofReal (D ω) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
        _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le
          (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hω.2) hrs)
    _ = K ^ r * ∫⁻ ω, ENNReal.ofReal (D ω) ^ s ∂μ :=
      lintegral_const_mul _ (hD.ennreal_ofReal.pow_const _)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr.le hK)
      (hmoment.trans_lt (by norm_num))

/-- Proposition 6.3 (finite maximum). The maximum of the ladder moments and one is finite, and if
strictly above one it is attained at a ladder index. The local observation-average formula in the
base-bound input is expanded by a let, pending its separate landing. -/
theorem finite_maximal_ladder_of_inputs (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_max_base_point :
      let observationAverage (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) : ℝ :=
        latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (j : ℤ) (a : Fin d → ℤ),
        let z : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
        let W := cube z j
        ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
          Measurable D ∧
          (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
            ∂M.P.toMeasure.completion) ≤ 2 ∧
          ∀ᵐ ω ∂M.P.toMeasure.completion,
            1 ≤ D ω ∧
            ∀ (n : ℤ), n + 2 ≤ j →
            ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
            ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
            let B := ⨆ (u : H1Function W) (g : VectorL2 W)
                (_ : IsNormalizedPair M j W (coeffField M.nu j ω) u g),
                ⨆ x : {x // x ∈ cellIndex d n (j - 2)},
                  (ENNReal.ofReal (observationAverage n e' obs p
                    (z + (3 : ℝ) ^ n • fun l ↦ (x.1 l : ℝ)) (n + 2)
                    (shrinkingAverageLimit u) u.grad)) ^ (1 / p)
            maximalAverage M n e' obs p j a ω ≤ B ∧
              B ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
                ENNReal.ofReal (D ω)) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ,
        let g := ladderScale g₀ (blockLength γ)
        let A := max 1 (⨆ a : Fin (k + 1), (∫⁻ ω,
          maximalAverage M n e' obs p (g a) 0 ω ^ (2 * p) ∂M.P.toMeasure.completion) ^ (1 / (2 * p)))
        A < ⊤ ∧ (1 < A → ∃ b : Fin (k + 1), A = (∫⁻ ω,
          maximalAverage M n e' obs p (g b) 0 ω ^ (2 * p) ∂M.P.toMeasure.completion) ^ (1 / (2 * p))) := by
  obtain ⟨C, γ₁, hC, hγ₁, hγ₁₄, hbase⟩ := e_max_base_point
  obtain ⟨γ₂, hγ₂, horder⟩ := finite_maximum_order C hC
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans hγ₁₄, ?_⟩
  intro γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ _ k g A
  have hr := horder γ hγ (hsmall.trans (min_le_right _ _))
    (hsmall.trans ((min_le_left _ _).trans hγ₁₄)) p hp hpr
  let f (a : Fin (k + 1)) := (∫⁻ ω, maximalAverage M n e' obs p (g a) 0 ω ^
    (2 * p) ∂M.P.toMeasure.completion) ^ (1 / (2 * p))
  have hfin (a : Fin (k + 1)) : f a < ⊤ := by
    have hg : n + 2 ≤ g a := by
      have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
      exact hg₀.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))
    obtain ⟨D, hD, hDm, hDa⟩ := hbase γ hγ (hsmall.trans (min_le_left _ _)) M hM hR (g a) 0
    exact finite_root_moment hD ENNReal.ofReal_ne_top (by positivity) hr
      (by
        filter_upwards [hDa] with ω hω
        obtain ⟨h₁, h₂⟩ := hω.2 n hg p hp hpr e' he' obs
        exact ⟨h₁.trans h₂, hω.1⟩) hDm
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := f)
  change max 1 (⨆ a, f a) < ⊤ ∧ (1 < max 1 (⨆ a, f a) → ∃ b, max 1 (⨆ a, f a) = f b)
  rw [← hb]
  refine ⟨max_lt (by norm_num) (hfin b), ?_⟩
  intro h
  have hb' : 1 < f b := by simpa only [lt_max_iff, lt_self_iff_false, false_or] using h
  exact ⟨b, max_eq_right hb'.le⟩

end AZCondensed.Maximal
