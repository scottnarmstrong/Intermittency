module

public import AnomalousScaling.Exports.Ellipticity
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.boundedCellError
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.UpdB.Shells.AnnulusTail
import QuenchedIntermittency.Ext.UpdB.Shells.CellTail

/-! # The cell and annular tails for divergence-form shells

Step C2 of `sections/13-bshells.tex` (lines 296–298).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Step C2 of the proof of Theorem 3.23(a) (cell and annular tails, `13-bshells.tex:296–297`): for
a law with bounded divergence-form shells with constant `M₁` and `γ ≤ γ₀(d, c*, M₁)`, (i) Lemma
10.5(ii) holds for `K ∈ [C₇M, γ^{−1/2}]` with `L = ⌊K²/(C₆M²)⌋`, and (ii) Lemma 10.6(i) holds for
`K ∈ [C₈M, γ^{−1/2}]` with `3^{c₅′K²/M²}` in place of `3^{c₅′K/M}` (constants as in
`boundedCellError_tail` and `annulusError_bounds`, existential here; every `z`). `ℰ(Q)` and `W_ι(z)`
are a.e.-measurable for the law. -/
theorem divForm_cell_annulus_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₃ C₆ C₇ c₂ c₅ C₈ C₁₀ c₄ c₅' c₇ : ℝ, 1 ≤ C₃ ∧ 1 ≤ C₆ ∧ 1 ≤ C₇ ∧ 0 < c₂ ∧ c₂ ≤ 1 ∧
      0 < c₅ ∧ c₅ ≤ 1 ∧ 1 ≤ C₈ ∧ 1 ≤ C₁₀ ∧ 0 < c₄ ∧ c₄ ≤ 1 ∧ 0 < c₅' ∧ c₅' ≤ 1 ∧
      0 < c₇ ∧ c₇ ≤ 1 ∧
    ∀ M1 : ℝ, 0 < M1 → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
        (∀ (z : Vec d) (n : ℤ), AEMeasurable (boundedCellError M z n) M.P.toMeasure) ∧
        (∀ (z : Vec d) (ι : ℤ), AEMeasurable (annulusError M ι z) M.P.toMeasure) ∧
      (∀ (z : Vec d) (n : ℤ) (K : ℝ), C₇ * (1 + M1) ≤ K → K ≤ γ ^ (-(1 / 2 : ℝ)) →
        M.P.toMeasure {ω | K * Real.sqrt γ < boundedCellError M z n ω} ≤
          ENNReal.ofReal (C₃ * Real.exp (-(c₂ * K ^ 2 *
              (3 : ℝ) ^ ((d : ℤ) * ⌊K ^ 2 / (C₆ * (1 + M1) ^ 2)⌋))) +
            2 * Real.exp (-(c₅ / γ)))) ∧
      ∀ (z : Vec d) (ι : ℤ) (K : ℝ), C₈ * (1 + M1) ≤ K → K ≤ γ ^ (-(1 / 2 : ℝ)) →
        M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M ι z ω} ≤
          ENNReal.ofReal (C₁₀ * Real.exp (-(c₄ * K ^ 2 * (3 : ℝ) ^ (c₅' * K ^ 2 / (1 + M1) ^ 2))) +
            C₁₀ * Real.exp (-(c₇ / γ))) := by
  obtain ⟨C₃, C₆, C₇, c₂, c₅, hC₃, hC₆, hC₇, hc₂, hc₂₁, hc₅, hc₅₁, hcell⟩ :=
    divForm_boundedCellError_tail d hd cstar hcstar
  obtain ⟨T, C, c₇, hT, hC, hc₇, hc₇₁, hann⟩ := annulusError_tail_of_cell_tail d (by omega)
    hcstar.1 (A := max C₃ 2) (hC₃.trans (le_max_left _ _)) one_pos le_rfl
  obtain ⟨g, hg, hann⟩ := hann c₅ hc₅
  let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
  have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let c₄ := min 1 (c₂ * a ^ 2)
  let c₅' := min 1 (a ^ 2 / (2 * C₆))
  have hc₄ : 0 < c₄ := lt_min one_pos (by positivity)
  have hc₅' : 0 < c₅' := lt_min one_pos (by positivity)
  let C₈ := max (max T (C₇ / a)) (max (T / c₄) (2 * C₆ / a ^ 2))
  have hC₈ : 1 ≤ C₈ := hT.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C₃, C₆, C₇, c₂, c₅, C₈, C, c₄, c₅', min c₇ (c₅ / 4), hC₃, hC₆, hC₇, hc₂, hc₂₁, hc₅, hc₅₁,
    hC₈, hC, hc₄, min_le_left _ _, hc₅', min_le_left _ _, lt_min hc₇ (by positivity),
    (min_le_left _ _).trans hc₇₁, ?_⟩
  intro M1 hM1
  obtain ⟨g₁, hg₁, hcell⟩ := hcell M1 hM1
  refine ⟨min g g₁, lt_min hg hg₁, ?_⟩
  intro γ hγ hγg M hM hrot hdiv
  have hcell := hcell γ hγ (hγg.trans (min_le_right _ _)) M hM hrot hdiv
  refine ⟨fun z n ↦ (measurable_boundedCellError M z n).aemeasurable,
    fun z ι ↦ (measurable_annulusError M ι z).aemeasurable, hcell, ?_⟩
  intro z ι K hK _
  let m := 1 + M1
  have hm : 1 ≤ m := by dsimp only [m]; linarith only [hM1]
  have hK₁ : C₈ ≤ K := (le_mul_of_one_le_right (zero_le_one.trans hC₈) hm).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le (hC₈.trans hK₁)
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hC₈.trans hK₁]
  let X := c₄ * K ^ 2 * (3 : ℝ) ^ (c₅' * K ^ 2 / m ^ 2)
  have hX : T ≤ X := by
    have h₁ : T / c₄ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK₁)
    have h₂ := (div_le_iff₀ hc₄).1 (h₁.trans hKsq)
    have h₃ : 1 ≤ (3 : ℝ) ^ (c₅' * K ^ 2 / m ^ 2) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [mul_comm] at h₂
    exact h₂.trans (le_mul_of_one_le_right (by positivity) h₃)
  refine hann hγ (hγg.trans (min_le_left _ _)) M hM hrot K X
    ((le_max_left _ _).trans ((le_max_left _ _).trans hK₁)) hX ?_ z ι
  intro y n i k hk
  let q := ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ i
  obtain ⟨hq, hkK, hksq⟩ : 1 ≤ q ∧ a * K ≤ k ∧ a ^ 2 * K ^ 2 * q ≤ k ^ 2 :=
    annular_level_bounds hK₀ i
  have hkM : C₇ * m ≤ k := by
    refine le_trans ?_ hkK
    have h₁ : C₇ / a ≤ C₈ := (le_max_right _ _).trans (le_max_left _ _)
    calc
      C₇ * m = a * (C₇ / a * m) := by field_simp
      _ ≤ a * (C₈ * m) := by gcongr
      _ ≤ a * K := mul_le_mul_of_nonneg_left hK ha.le
  have hkγ : k ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).2 hk
  refine (hcell y n k hkM hkγ).trans (ENNReal.ofReal_le_ofReal (add_le_add ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)))
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (zero_le_one.trans (hC₃.trans (le_max_left _ _)))
  have hx₀ : 0 < C₆ * m ^ 2 := by positivity
  have hx : a ^ 2 * K ^ 2 / (C₆ * m ^ 2) ≤ k ^ 2 / (C₆ * m ^ 2) := by
    apply div_le_div_of_nonneg_right _ hx₀.le
    exact (le_mul_of_one_le_right (by positivity) hq).trans hksq
  have hx₂ : 2 ≤ a ^ 2 * K ^ 2 / (C₆ * m ^ 2) := by
    rw [le_div_iff₀ hx₀]
    have h₁ : 2 * C₆ / a ^ 2 ≤ C₈ := (le_max_right _ _).trans (le_max_right _ _)
    have h₂ : 2 * C₆ ≤ C₈ * a ^ 2 := (div_le_iff₀ (by positivity)).1 h₁
    have h₃ : C₈ * m ^ 2 ≤ K ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hK 2)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hC₈]) (sq_nonneg m)
    calc
      _ = 2 * C₆ * m ^ 2 := by ring
      _ ≤ C₈ * a ^ 2 * m ^ 2 := by gcongr
      _ = a ^ 2 * (C₈ * m ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hfloor : c₅' * K ^ 2 / m ^ 2 ≤ (d : ℝ) * ((⌊k ^ 2 / (C₆ * m ^ 2)⌋ : ℤ) : ℝ) := by
    have h₁ : a ^ 2 * K ^ 2 / (C₆ * m ^ 2) / 2 ≤ ((⌊k ^ 2 / (C₆ * m ^ 2)⌋ : ℤ) : ℝ) := by
      linarith only [Int.lt_floor_add_one (k ^ 2 / (C₆ * m ^ 2)), hx, hx₂]
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h₀ : 0 ≤ ((⌊k ^ 2 / (C₆ * m ^ 2)⌋ : ℤ) : ℝ) := le_trans (by positivity) h₁
    refine le_trans ?_ (h₁.trans (le_mul_of_one_le_left h₀ hd₁))
    calc
      _ ≤ a ^ 2 / (2 * C₆) * K ^ 2 / m ^ 2 := by
        have := min_le_right 1 (a ^ 2 / (2 * C₆))
        gcongr
      _ = _ := by field_simp
  have hpow : (3 : ℝ) ^ (c₅' * K ^ 2 / m ^ 2) ≤ (3 : ℝ) ^ ((d : ℤ) * ⌊k ^ 2 / (C₆ * m ^ 2)⌋) := by
    rw [← Real.rpow_intCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
  calc
    X * q = c₄ * (K ^ 2 * q) * (3 : ℝ) ^ (c₅' * K ^ 2 / m ^ 2) := by dsimp only [X]; ring
    _ ≤ c₂ * a ^ 2 * (K ^ 2 * q) * (3 : ℝ) ^ (c₅' * K ^ 2 / m ^ 2) := by
      have := min_le_right 1 (c₂ * a ^ 2)
      gcongr
    _ = c₂ * (a ^ 2 * K ^ 2 * q) * (3 : ℝ) ^ (c₅' * K ^ 2 / m ^ 2) := by ring
    _ ≤ _ := by gcongr

end QuenchedIntermittency
