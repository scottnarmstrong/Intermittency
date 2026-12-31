module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QuenchedIntermittency.Ext.Upd.Annulus.AnnularAnalytic
import QuenchedIntermittency.Ext.Upd.Annulus.AnnularTail
import QuenchedIntermittency.Ext.Upd.Annulus.AnnulusUnion
import QuenchedIntermittency.Ext.Upd.Annulus.CellSharp
import QuenchedIntermittency.Ext.Upd.Annulus.CellTail
import QuenchedIntermittency.Ext.Upd.Annulus.Independence
import QuenchedIntermittency.Ext.Upd.Annulus.Law

/-! # Cell and annular estimates on a common bounded-shell range

These are the measurability, joint law and probability clauses of
Lemmas 10.5–10.6.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemmas 10.5–10.6 with the same small-intensity range and threshold
parameter in all clauses. -/
theorem cell_and_annulus_estimates (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ (C₃ C₆ C₇ c₂ c₅ c₆ ε₁ C₈ C₁₀ c₄ c₅' c₇ C : ℝ),
      1 ≤ C₃ ∧ 1 ≤ C₆ ∧ 1 ≤ C₇ ∧ 0 < c₂ ∧ c₂ ≤ 1 ∧ 0 < c₅ ∧ c₅ ≤ 1 ∧
      0 < c₆ ∧ c₆ ≤ 1 ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧
      1 ≤ C₈ ∧ 1 ≤ C₁₀ ∧ 0 < c₄ ∧ c₄ ≤ 1 ∧ 0 < c₅' ∧ c₅' ≤ 1 ∧
      0 < c₇ ∧ c₇ ≤ 1 ∧ 0 < C ∧
    ∀ M0 : ℝ, 0 < M0 → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      (∀ (z : Vec d) (n : ℤ), AEMeasurable (boundedCellError M z n) M.P.toMeasure) ∧
      (∀ (z : Vec d) (ι : ℤ), AEMeasurable (annulusError M ι z) M.P.toMeasure) ∧
      (∀ z : Vec d,
        Measure.map (fun ω (ι : ℤ) ↦ annulusError M ι z ω) M.P.toMeasure =
          Measure.map (fun ω (ι : ℤ) ↦ annulusError M ι 0 ω) M.P.toMeasure) ∧
      (∀ (z : Vec d) (n : ℤ),
        (∀ u : ℝ, 0 < u → M.P.toMeasure {ω | u < boundedCellError M z n ω} ≤
          ENNReal.ofReal (C₃ * Real.exp (-(c₆ * u ^ 2 / γ)) +
            C₃ * Real.exp (-(c₆ * u ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ))))) ∧
        ∀ K : ℝ, C₇ * (1 + M0) ≤ K → K ≤ ε₁ * γ ^ (-(1 / 2 : ℝ)) →
          M.P.toMeasure {ω | K * Real.sqrt γ < boundedCellError M z n ω} ≤
            ENNReal.ofReal (C₃ * Real.exp (-(c₂ * K ^ 2 *
                (3 : ℝ) ^ ((d : ℤ) * ⌊K / (C₆ * (1 + M0))⌋))) +
              2 * Real.exp (-(c₅ / γ)))) ∧
      ((∀ ι : ℤ,
        (∀ K : ℝ, C₈ * (1 + M0) ≤ K → K ≤ ε₁ * γ ^ (-(1 / 2 : ℝ)) →
          M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M ι 0 ω} ≤
            ENNReal.ofReal (C₁₀ * Real.exp (-(c₄ * K ^ 2 * (3 : ℝ) ^ (c₅' * K / (1 + M0)))) +
              C₁₀ * Real.exp (-(c₇ / γ)))) ∧
        (∀ u : ℝ, ε₁ ≤ u →
          M.P.toMeasure {ω | ENNReal.ofReal u < annulusError M ι 0 ω} ≤
            ENNReal.ofReal (C₁₀ * Real.exp (-(c₇ * u ^ 2 / γ)) +
              C₁₀ * Real.exp (-(c₇ * u ^ (1 / 2 : ℝ) * Real.exp (c₇ / γ))))) ∧
        ∫⁻ ω, annulusError M ι 0 ω ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (C ^ 2 * γ)) ∧
      ∀ S : Finset ℤ, (∀ ι ∈ S, ∀ ι' ∈ S, ι < ι' →
          ⌈Real.logb 3 (9 * Real.sqrt d + 6)⌉ ≤ ι' - ι) →
        iIndepFun (fun (ι : S) (ω : ℤ → ShellField d) ↦ annulusError M ι 0 ω) M.P.toMeasure) := by
  intro cstar hcstar
  obtain ⟨A₁, c₆, hA₁, hc₆, hc₆₁, g₁, hg₁, hcell⟩ := boundedCellError_tail d hcstar.1
  obtain ⟨A₂, C₆, C₇, c₂, c₅, ε₁, hA₂, hC₆, hC₇, hc₂, hc₂₁, hc₅, hc₅₁, hε, hε₁, hsharp⟩ :=
    boundedCellError_sharp_tail d hd cstar hcstar.1
  obtain ⟨A₃, c₇', C, hA₃, hc₇', _, hC, g₃, hg₃, hann⟩ :=
    annulusError_tail_and_second_moment d hcstar.1
  let C₃ := max A₁ A₂
  have hC₃ : 1 ≤ C₃ := hA₁.trans (le_max_left _ _)
  obtain ⟨C₈, A₄, c₄, c₅', c₇'', hC₈, hA₄, hc₄, hc₄₁, hc₅', hc₅'₁, hc₇'', hc₇''₁, hC₈A, hsum⟩ :=
    annular_cell_series d (by omega) hC₃ hC₆ hc₂ hc₅ hc₆ hε hε₁
  let C₁₀ := max A₃ A₄
  let c₇ := min c₇' c₇''
  have hc₇ : 0 < c₇ := lt_min hc₇' hc₇''
  refine ⟨C₃, C₆, C₇, c₂, c₅, c₆, ε₁, C₈, C₁₀, c₄, c₅', c₇, C, hC₃, hC₆, hC₇,
    hc₂, hc₂₁, hc₅, hc₅₁, hc₆, hc₆₁, hε, hε₁, hC₈, hA₃.trans (le_max_left _ _),
    hc₄, hc₄₁, hc₅', hc₅'₁, hc₇, (min_le_right _ _).trans hc₇''₁, hC, ?_⟩
  intro M0 hM0
  obtain ⟨g₂, hg₂, hsharp⟩ := hsharp M0 hM0
  let γ₀ := min g₂ (min g₁ (min g₃ 1))
  refine ⟨γ₀, lt_min hg₂ (lt_min hg₁ (lt_min hg₃ one_pos)), ?_⟩
  intro γ hγ hγ₀ M hM hrot hbound
  have hγ₂ := hγ₀.trans (min_le_left g₂ _)
  have hrest := hγ₀.trans (min_le_right g₂ _)
  have hγ₁ := hrest.trans (min_le_left g₁ _)
  have hrest' := hrest.trans (min_le_right g₁ _)
  have hγ₃ := hrest'.trans (min_le_left g₃ 1)
  have hγone := hrest'.trans (min_le_right g₃ 1)
  have hBasic (z : Vec d) (n : ℤ) (u : ℝ) (hu : 0 < u) :=
    (hcell γ hγ hγ₁ M hM z n u hu).trans (ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (Real.exp_pos _).le)))
  have hSharp (z : Vec d) (n : ℤ) (K : ℝ) (hK : C₇ * (1 + M0) ≤ K) (hK' : K ≤ ε₁ * γ ^ (-(1 / 2 : ℝ))) :=
    (hsharp γ hγ hγ₂ M hM hrot hbound z n K hK hK').trans (ENNReal.ofReal_le_ofReal
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) (Real.exp_pos _).le) le_rfl))
  refine ⟨fun z n ↦ (measurable_boundedCellError M z n).aemeasurable,
    fun z ι ↦ (measurable_annulusError M ι z).aemeasurable,
    annulusError_joint_law M hrot, fun z n ↦ ⟨hBasic z n, hSharp z n⟩,
    ⟨?_, annulusError_independent M⟩⟩
  intro ι
  have hAnn := hann γ hγ hγ₃ M hM ι
  refine ⟨fun K hK _ ↦ ?_, fun u hu ↦ ?_, hAnn.2⟩
  · have hM0' : 1 ≤ 1 + M0 := by linarith only [hM0]
    have hK₀ : 0 < K := (mul_pos (zero_lt_one.trans_le hC₈) (zero_lt_one.trans_le hM0')).trans_le hK
    let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
    have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    let k (i : ℕ) := a * (3 : ℝ) ^ ((i : ℝ) / 128) * K
    let u i := k i * Real.sqrt γ
    let b i := if u i ≤ ε₁ then ENNReal.ofReal (C₃ * Real.exp (-(c₂ * (k i)^2 *
        (3 : ℝ) ^ ((d : ℤ) * ⌊k i / (C₆ * (1 + M0))⌋))) + 2 * Real.exp (-(c₅ / γ))) else
        ENNReal.ofReal (C₃ * Real.exp (-(c₆ * (u i)^2 / γ)) +
          C₃ * Real.exp (-(c₆ * (u i) ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ))))
    have halloc := annulus_allocations (v := K * Real.sqrt γ) (by positivity)
    have halloc' : ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1))) *
        ENNReal.ofReal (u i) ≤ ENNReal.ofReal (K * Real.sqrt γ) := by
      simpa only [u, k, a, mul_assoc] using halloc
    refine (annulus_union M ι u (K * Real.sqrt γ) halloc' b ?_).trans ?_
    · intro i z
      by_cases hi : u i ≤ ε₁
      · rw [show b i = _ from ite_eq_left hi]
        have hfloor : k i ≤ ε₁ * γ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
          exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).2 hi
        have hki : C₇ * (1 + M0) ≤ k i := by
          have hpow : 1 ≤ (3 : ℝ) ^ ((i : ℝ) / 128) := Real.one_le_rpow (by norm_num) (by positivity)
          calc
            _ ≤ (a * C₈) * (1 + M0) := mul_le_mul_of_nonneg_right hC₈A (by positivity)
            _ = a * (C₈ * (1 + M0)) := by ring
            _ ≤ a * K := mul_le_mul_of_nonneg_left hK ha.le
            _ ≤ k i := by
              dsimp only [k]
              rw [mul_right_comm a]
              exact le_mul_of_one_le_right (by positivity) hpow
        exact hSharp z (ι - 1 - i) (k i) hki hfloor
      · rw [show b i = _ from ite_eq_right hi]
        exact hBasic z (ι - 1 - i) (u i) (hε.trans (lt_of_not_ge hi))
    · have h := hsum hγ hγone hM0' hK b
        (fun i _ hi ↦ by
          change u i ≤ ε₁ at hi
          simp only [b, ite_eq_left hi]
          exact le_rfl)
        (fun i hi ↦ by
          change ε₁ < u i at hi
          simp only [b, ite_eq_right (not_le.mpr hi)]
          exact le_rfl)
      refine h.trans (ENNReal.ofReal_le_ofReal (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right A₃ A₄) (Real.exp_pos _).le) ?_))
      exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg
        (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le))) (Real.exp_pos _).le
        (zero_le_one.trans (hA₃.trans (le_max_left _ _)))
  · have hu₀ := hε.trans_le hu
    refine (hAnn.1 u hu₀).trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
    · exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg u)) hγ.le)))
        (Real.exp_pos _).le (zero_le_one.trans (hA₃.trans (le_max_left _ _)))
    · have hce : c₇ * u ^ (1 / 2 : ℝ) * Real.exp (c₇ / γ) ≤
          c₇' * u ^ (1 / 2 : ℝ) * Real.exp (c₇' / γ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hu₀.le _))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le))
          (Real.exp_pos _).le (by positivity)
      exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg hce))
        (Real.exp_pos _).le (zero_le_one.trans (hA₃.trans (le_max_left _ _)))

end QuenchedIntermittency
