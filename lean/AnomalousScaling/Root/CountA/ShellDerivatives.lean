module

public import AnomalousScaling.Root.CountA.ShellColumn
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Root.Near.Radius
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Weighted.TransferB.Shells
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Tactic.Linarith

/-!
# Derivative bounds from the parent shell column

Higher shells enter the below-child transfer of
`sections/07-root.tex:369–375` with the full scale discount.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

private theorem countA_shellWeight_le {d : ℕ} (γ : ℝ) (k : ℤ)
    {S : Set (Vec d)} (hS : Bornology.IsBounded S) (j : ShellField d) {x : Vec d} (hx : x ∈ S) :
    shellWeight k j x ≤ (3 : ℝ) ^ (γ * (k : ℝ)) * (shellSize γ k S j).toReal := by
  have hp := Real.rpow_pos_of_pos three_pos (γ * (k : ℝ))
  have hs : ENNReal.ofReal (shellWeight k j x) ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) *
      shellSize γ k S j := by
    rw [shellSize, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, ← Real.rpow_add three_pos,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact le_iSup₂ (f := fun z (_ : z ∈ S) ↦ ENNReal.ofReal (shellWeight k j z)) x hx
  have ht := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hp.le ENNReal.toReal_nonneg)
    (show ENNReal.ofReal (shellWeight k j x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ)) * (shellSize γ k S j).toReal) by
        rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal
          (Weighted.transferShellSize_ne_top γ k hS j)]
        exact hs)
  rw [ENNReal.toReal_ofReal'] at ht
  exact (le_max_left _ _).trans ht

private theorem countA_shell_discount {γ : ℝ} {i l k : ℤ} (hi : i ≤ l) (hk : l < k) {p : ℤ}
    (hp : 1 ≤ p) :
    (3 : ℝ) ^ (p * i) * (3 : ℝ) ^ (γ * (k : ℝ)) ≤
      (3 : ℝ) ^ (p * k) * ((3 : ℝ) ^ ((i : ℝ) - l + γ * l) *
        (3 : ℝ) ^ (-(1 - γ) * max ((k - l : ℤ) : ℝ) 0)) := by
  have hki : (i : ℝ) ≤ k := by exact_mod_cast hi.trans hk.le
  have hkl : 0 ≤ ((k - l : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hk.le
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [max_eq_left hkl, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
    ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by nlinarith only [mul_nonneg (sub_nonneg.2 hki) (sub_nonneg.2 hpR)])

private theorem countA_sum_derivative_budget {d : ℕ} (γ : ℝ) (V : Window d)
    {i l₁ c : ℤ} (hi : i ≤ V.scale) (hl : l₁ ≤ V.scale)
    (ω : ℤ → ShellField d) {x : Vec d} (hx : x ∈ V.nbhd (rhoC d + 1)) :
    let I := Finset.Ioc V.scale c
    let B := (3 : ℝ) ^ ((i : ℝ) - V.scale + γ * V.scale) *
      ∑ k ∈ Finset.Ioc l₁ c,
        (3 : ℝ) ^ (-(1 - γ) * max ((k - V.scale : ℤ) : ℝ) 0) *
          (shellSize γ k (V.nbhd (rhoC d + 1)) (ω k)).toReal
    (3 : ℝ) ^ i * matrixDerivativeNorm (∑ k ∈ I, ShellField.deriv (ω k) x) ≤ B ∧
      (3 : ℝ) ^ (2 * i) * matrixSecondDerivativeNorm (∑ k ∈ I, ShellField.secondDeriv (ω k) x) ≤ B := by
  intro I B
  let S := V.nbhd (rhoC d + 1)
  let a := (3 : ℝ) ^ ((i : ℝ) - V.scale + γ * V.scale)
  let w (k : ℤ) := (3 : ℝ) ^ (-(1 - γ) * max ((k - V.scale : ℤ) : ℝ) 0) *
    (shellSize γ k S (ω k)).toReal
  have hweights (k : ℤ) : 0 ≤ w k :=
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hS := rootNear_isBounded_nbhd V (rhoC d + 1)
  have hsum : ∑ k ∈ I, a * w k ≤ B := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Ioc.2 ⟨hl.trans_lt (Finset.mem_Ioc.1 hk).1, (Finset.mem_Ioc.1 hk).2⟩)
      (fun k _ _ ↦ hweights k)) (Real.rpow_nonneg zero_le_three _)
  have hterm (p : ℤ) (hp : 1 ≤ p) (k : ℤ) (hk : k ∈ I) (D : ℝ)
      (hW : (3 : ℝ) ^ (p * k) * D ≤ shellWeight k (ω k) x) :
      (3 : ℝ) ^ (p * i) * D ≤ a * w k := by
    let u := (shellSize γ k S (ω k)).toReal
    let w₀ := (3 : ℝ) ^ (-(1 - γ) * max ((k - V.scale : ℤ) : ℝ) 0)
    have hku := countA_shellWeight_le γ k hS (ω k) hx
    have hz : 0 < (3 : ℝ) ^ (p * k) := zpow_pos three_pos _
    have hratio := countA_shell_discount (γ := γ) hi (Finset.mem_Ioc.1 hk).1 hp
    have hd := mul_le_mul_of_nonneg_left (hW.trans hku) (zpow_nonneg zero_le_three (p * i))
    have hu := mul_le_mul_of_nonneg_right hratio (show 0 ≤ u from ENNReal.toReal_nonneg)
    apply le_of_mul_le_mul_left _ hz
    change (3 : ℝ) ^ (p * k) * ((3 : ℝ) ^ (p * i) * D) ≤
      (3 : ℝ) ^ (p * k) * (a * (w₀ * u))
    change (3 : ℝ) ^ (p * i) * ((3 : ℝ) ^ (p * k) * D) ≤
      (3 : ℝ) ^ (p * i) * ((3 : ℝ) ^ (γ * (k : ℝ)) * u) at hd
    change (3 : ℝ) ^ (p * i) * (3 : ℝ) ^ (γ * (k : ℝ)) * u ≤
      (3 : ℝ) ^ (p * k) * (a * w₀) * u at hu
    nlinarith only [hd, hu]
  have hD (k : ℤ) := matrixDerivativeNorm_nonneg (ShellField.deriv (ω k) x)
  have hT (k : ℤ) := matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω k) x)
  have hW (k : ℤ) : (3 : ℝ) ^ k * matrixDerivativeNorm (ShellField.deriv (ω k) x) ≤
      shellWeight k (ω k) x ∧ (3 : ℝ) ^ (2 * k) *
        matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x) ≤ shellWeight k (ω k) x := by
    unfold shellWeight
    have h₀ := matrixOperatorNorm_nonneg (ω k x)
    have h₁ := mul_nonneg (zpow_nonneg zero_le_three k) (hD k)
    have h₂ := mul_nonneg (zpow_nonneg zero_le_three (2 * k)) (hT k)
    exact ⟨by linarith only [h₀, h₂], by linarith only [h₀, h₁]⟩
  constructor
  · refine (mul_le_mul_of_nonneg_left (Finset.le_sum_of_subadditive
      matrixDerivativeNorm Provider.Stream.matrixDerivativeNorm_zero_le
      matrixDerivativeNorm_add_le I (fun k ↦ ShellField.deriv (ω k) x)) (zpow_nonneg zero_le_three _)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k hk ↦ by
      have ht := hterm 1 le_rfl k hk (matrixDerivativeNorm (ShellField.deriv (ω k) x))
        (by simpa only [one_mul] using (hW k).1)
      simpa only [one_mul] using ht).trans hsum
  · refine (mul_le_mul_of_nonneg_left (Finset.le_sum_of_subadditive
      matrixSecondDerivativeNorm Provider.Stream.matrixSecondDerivativeNorm_zero_le
      matrixSecondDerivativeNorm_add_le I (fun k ↦ ShellField.secondDeriv (ω k) x)) (zpow_nonneg zero_le_three _)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k hk ↦ hterm 2 (by norm_num) k hk _ (hW k).2).trans hsum

/-- On any measurable subset of the parent path region, the difference
between the cutoffs above the parent has size at scale `i` discounted by
`3^(i-l₀)`. The source comparator bound converts this estimate to
`3^(-(1-γ)(l₀-i)) 𝔪`. -/
theorem countA_skewSize_shellBand_le {d : ℕ} {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (V : Window d) {i l₁ c : ℤ} (hi : i ≤ V.scale) (hl : l₁ ≤ V.scale) (hc : V.scale ≤ c)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hsub : U ⊆ V.nbhd (rhoC d + 1))
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) :
    skewSize σ i U (shellBand ω V.scale c) ≤ ENNReal.ofReal
      (2 * σ⁻¹ * (3 : ℝ) ^ ((i : ℝ) - V.scale + γ * V.scale) *
        (Real.sqrt γ)⁻¹ * countA_shellColumn γ V l₁ c ω) := by
  let I := Finset.Ioc V.scale c
  let K := shellBand ω V.scale c
  let B := (3 : ℝ) ^ ((i : ℝ) - V.scale + γ * V.scale) *
    ∑ k ∈ Finset.Ioc l₁ c,
      (3 : ℝ) ^ (-(1 - γ) * max ((k - V.scale : ℤ) : ℝ) 0) *
        (shellSize γ k (V.nbhd (rhoC d + 1)) (ω k)).toReal
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (Real.rpow_nonneg zero_le_three _) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
  have hK : K = fun x ↦ ∑ k ∈ I, ω k x := by
    funext x
    simp only [K, I, shellBand, cutoffSum, dite_eq_left hω]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hc,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have hD : fderiv ℝ K = fun x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x := by
    rw [hK]
    funext x
    have h : HasFDerivAt (fun x ↦ ∑ k ∈ I, ω k x)
        (∑ k ∈ I, ShellField.deriv (ω k) x) x :=
      HasFDerivAt.fun_sum (u := I) (A := fun k y ↦ ω k y)
        (A' := fun k ↦ ShellField.deriv (ω k) x) (fun k _ ↦ (ω k).hasFDerivAt x)
    exact h.fderiv
  have hT (x : Vec d) : fderiv ℝ (fderiv ℝ K) x = ∑ k ∈ I, ShellField.secondDeriv (ω k) x := by
    rw [hD]
    exact (HasFDerivAt.fun_sum fun k _ ↦ (ω k).deriv_hasFDerivAt x).fderiv
  have hess (j : ℤ) (D : Vec d → ℝ) (hD' : ∀ x ∈ U, (3 : ℝ) ^ j * D x ≤ B) :
      ENNReal.ofReal ((3 : ℝ) ^ j) *
        essSup (fun x ↦ ENNReal.ofReal (D x)) (volume.restrict U) ≤ ENNReal.ofReal B := by
    have hp : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos three_pos _
    have h' : essSup (fun x ↦ ENNReal.ofReal (D x)) (volume.restrict U) ≤
        ENNReal.ofReal (B / (3 : ℝ) ^ j) :=
      essSup_le_of_ae_le _ (by
        filter_upwards [ae_restrict_mem hU] with x hx
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hp).2 (hD' x hx)))
    refine (mul_le_mul_right h' _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  have he : 2 * σ⁻¹ * (3 : ℝ) ^ ((i : ℝ) - V.scale + γ * V.scale) *
      (Real.sqrt γ)⁻¹ * countA_shellColumn γ V l₁ c ω = σ⁻¹ * (B + B) := by
    unfold countA_shellColumn
    dsimp only [B]
    field_simp [Real.sqrt_pos.2 hγ |>.ne']
    ring
  change skewSize σ i U K ≤ _
  rw [he, ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_add hB hB, skewSize]
  refine mul_le_mul_right (add_le_add (hess i _ fun x hx ↦ ?_) (hess (2 * i) _ fun x hx ↦ ?_)) _
  · rw [Provider.BadEvents.frozen_matrixDerivativeNorm_eq, hD]
    exact (countA_sum_derivative_budget γ V hi hl ω (hsub hx)).1
  · rw [Provider.BadEvents.frozen_matrixSecondDerivativeNorm_eq]
    erw [hT x]
    exact (countA_sum_derivative_budget γ V hi hl ω (hsub hx)).2

end AnomalousScaling.Root
