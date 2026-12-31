module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.boundedCellError
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.UpdB.Shells.AnnulusTail
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianCell

/-! # The cell and annular tails for Laplacian shells

Step A5 of `sections/13-bshells.tex` (lines 90–113).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Step A5 of the proof of Theorem 3.22(a) (cell and annular tails, e.bsA.cell, `13-bshells.tex:90–94`).
There are `C_A ≥ 1`, `c_A ∈ (0, 1]` and `L₀ ≥ 1` (at least the level of Lemma 10.5's proof), and for every
`L ≥ L₀` a number `γ′_L > 0` depending only on `d, c*, M₂, L`, such that for `γ ≤ γ′_L`, every law with
bounded Laplacian shells with constant `M₂`, every cube `Q = z + □_n`, `ι ∈ ℤ` and `K ∈ [C_A M, γ^{−1/2}/2]`,
with `η′_L = L^{−2}3^{−4L}`:
`ℙ[ℰ(Q) > K√γ] + ℙ[W_ι(z) > K√γ] ≤ C_A exp(−c_A K² 3^{dL}) + C_A exp(−c_A η′_L/γ)`. `ℰ(Q)` and `W_ι(z)` are
a.e.-measurable for the law, so both tails are probabilities of events in the completion. -/
theorem laplacian_cell_annulus_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ CA cA : ℝ, 1 ≤ CA ∧ 0 < cA ∧ cA ≤ 1 ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ M2 : ℝ, 0 < M2 →
    ∀ L : ℕ, L₀ ≤ L → ∃ γL : ℝ, 0 < γL ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γL →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M2) →
        (∀ (z : Vec d) (n : ℤ), AEMeasurable (boundedCellError M z n) M.P.toMeasure) ∧
        (∀ (z : Vec d) (ι : ℤ), AEMeasurable (annulusError M ι z) M.P.toMeasure) ∧
      ∀ (z : Vec d) (n ι : ℤ) (K : ℝ), CA * (1 + M2) ≤ K → K ≤ γ ^ (-(1 / 2 : ℝ)) / 2 →
        M.P.toMeasure {ω | K * Real.sqrt γ < boundedCellError M z n ω} +
            M.P.toMeasure {ω | ENNReal.ofReal (K * Real.sqrt γ) < annulusError M ι z ω} ≤
          ENNReal.ofReal (CA * Real.exp (-(cA * K ^ 2 * (3 : ℝ) ^ (d * L))) +
            CA * Real.exp (-(cA * (((L : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ (-(4 * (L : ℝ)))) / γ))) := by
  obtain ⟨A, c₂, c₅, C₇, hA, hc₂, hc₅, hC₇, hcell⟩ :=
    laplacian_boundedCellError_tail d hd cstar hcstar
  obtain ⟨T, C, c₇, hT, hC, hc₇, -, hann⟩ := annulusError_tail_of_cell_tail d (by omega)
    hcstar.1 hA one_pos le_rfl
  obtain ⟨g, hg, hann⟩ := hann c₅ hc₅
  let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
  have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have ha₁ : a ≤ 1 := sub_le_self _ (by positivity)
  let c := c₂ * a ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  let c' := min c₇ (c₅ / 4)
  have hc' : 0 < c' := lt_min hc₇ (by positivity)
  let cA := min 1 (min c c')
  have hcA : 0 < cA := lt_min one_pos (lt_min hc hc')
  have hcA₁ : cA ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hcA₂ : cA ≤ c' := (min_le_right _ _).trans (min_le_right _ _)
  let CA := max (A + C) (max (max T (C₇ / a)) (T / c))
  have hCA : 1 ≤ CA := (by linarith only [hA, hC] : 1 ≤ A + C).trans (le_max_left _ _)
  have hCA₀ : 0 ≤ CA := zero_le_one.trans hCA
  refine ⟨CA, cA, hCA, hcA, min_le_left _ _, 2, by norm_num, ?_⟩
  intro M2 hM2 L hL
  obtain ⟨g₁, hg₁, hcell⟩ := hcell M2 hM2 L hL
  refine ⟨min g g₁, lt_min hg hg₁, ?_⟩
  intro γ hγ hγg M hM hrot hlap
  have hcell := hcell γ hγ (hγg.trans (min_le_right _ _)) M hM hrot hlap
  refine ⟨fun z n ↦ (measurable_boundedCellError M z n).aemeasurable,
    fun z ι ↦ (measurable_annulusError M ι z).aemeasurable, ?_⟩
  intro z n ι K hK _
  let m := 1 + M2
  have hm : 1 ≤ m := by dsimp only [m]; linarith only [hM2]
  have hK₁ : CA ≤ K := (le_mul_of_one_le_right hCA₀ hm).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le (hCA.trans hK₁)
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hCA.trans hK₁]
  have hT₁ : T ≤ CA := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hT₂ : C₇ / a ≤ CA := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hT₃ : T / c ≤ CA := (le_max_right _ _).trans (le_max_right _ _)
  let D := (3 : ℝ) ^ (d * L)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  let X := c * K ^ 2 * D
  have hX : T ≤ X := by
    have h := (div_le_iff₀ hc).1 ((hT₃.trans hK₁).trans hKsq)
    rw [mul_comm] at h
    exact h.trans (le_mul_of_one_le_right (by positivity) hD)
  have haK : C₇ * m ≤ a * K := by
    calc
      C₇ * m = a * (C₇ / a * m) := by field_simp
      _ ≤ a * (CA * m) := by gcongr
      _ ≤ a * K := mul_le_mul_of_nonneg_left hK ha.le
  have h₂ := hann hγ (hγg.trans (min_le_left _ _)) M hM hrot K X (hT₁.trans hK₁) hX (by
    intro y n i k _
    let q := ((3 : ℝ) ^ (1 / 256 : ℝ)) ^ i
    obtain ⟨-, hkK, hksq⟩ : 1 ≤ q ∧ a * K ≤ k ∧ a ^ 2 * K ^ 2 * q ≤ k ^ 2 :=
      annular_level_bounds hK₀ i
    refine (hcell y n k (haK.trans hkK)).trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (zero_le_one.trans hA)
    calc
      X * q = c₂ * (a ^ 2 * K ^ 2 * q) * D := by dsimp only [X, c]; ring
      _ ≤ _ := by gcongr) z ι
  have h₁ := hcell z n K ((haK.trans (mul_le_of_le_one_left hK₀.le ha₁)))
  refine (add_le_add h₁ h₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let η := ((L : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ (-(4 * (L : ℝ)))
  have hη₀ : 0 ≤ η := by dsimp only [η]; positivity
  have hη : η ≤ 1 := by
    refine (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ ?_)) ?_ (by positivity)
      zero_le_one).trans_eq (one_mul 1)
    · exact_mod_cast (by omega : 1 ≤ L)
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.2 (by positivity))
  let e₁ := Real.exp (-(cA * K ^ 2 * D))
  let e₂ := Real.exp (-(cA * η / γ))
  have f₁ : Real.exp (-X) ≤ e₁ := Real.exp_le_exp.2 (neg_le_neg (by dsimp only [X]; gcongr))
  have f₂ : Real.exp (-(c₂ * K ^ 2 * D)) ≤ e₁ := by
    have : cA ≤ c₂ := hcA₁.trans (mul_le_of_le_one_right hc₂.le (pow_le_one₀ ha.le ha₁))
    exact Real.exp_le_exp.2 (neg_le_neg (by gcongr))
  have hrate {x : ℝ} (hx : cA ≤ x) : Real.exp (-(x / γ)) ≤ e₂ := by
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hγ.le))
    exact (mul_le_of_le_one_right hcA.le hη).trans hx
  have f₃ : Real.exp (-(c' / γ)) ≤ e₂ := hrate hcA₂
  have f₄ : Real.exp (-(c₅ / γ)) ≤ e₂ :=
    hrate (hcA₂.trans ((min_le_right _ _).trans (by linarith only [hc₅])))
  have hAC : A + C ≤ CA := le_max_left _ _
  have hA₀ := zero_le_one.trans hA
  have hC₀ := zero_le_one.trans hC
  change A * Real.exp (-(c₂ * K ^ 2 * D)) + A * Real.exp (-(c₅ / γ)) +
    (C * Real.exp (-X) + C * Real.exp (-(c' / γ))) ≤ CA * e₁ + CA * e₂
  calc
    _ ≤ A * e₁ + A * e₂ + (C * e₁ + C * e₂) := by gcongr
    _ = (A + C) * e₁ + (A + C) * e₂ := by ring
    _ ≤ _ := by gcongr

end QuenchedIntermittency
