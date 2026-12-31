module

public import AnomalousScaling.Exports.LagrangianP2QTail
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Prelim.Count.ShellTails

/-! # The deterministic shell terms in the annular decomposition

A single global bound for the weighted (C^2) size of each shell controls both
shell terms in ABK26's annular decomposition.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section4.Provider.MinimalScale Algsuperdiff.Section4.Provider.Proportion
open Algsuperdiff.Probability
open AnomalousScaling.Root ShellField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem shellWeight_le_of_shellSize_univ {γ M₀ : ℝ} {k : ℤ} {a : ShellField d}
    (hM₀ : 0 ≤ M₀) (h : shellSize γ k Set.univ a ≤ ENNReal.ofReal M₀) (x : Vec d) :
    shellWeight k a x ≤ (3 : ℝ) ^ (γ * (k : ℝ)) * M₀ := by
  let R : ℝ := (3 : ℝ) ^ (γ * (k : ℝ))
  have hR : 0 < R := by dsimp [R]; positivity
  have he : ENNReal.ofReal R * ENNReal.ofReal ((3 : ℝ) ^ (-(γ * (k : ℝ)))) = 1 := by
    rw [← ENNReal.ofReal_mul hR.le, show
      R * (3 : ℝ) ^ (-(γ * (k : ℝ))) = 1 by
        dsimp only [R]
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero], ENNReal.ofReal_one]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR.le hM₀)).1
  rw [ENNReal.ofReal_mul hR.le]
  have hw : ENNReal.ofReal (shellWeight k a x) ≤
      ⨆ y ∈ (Set.univ : Set (Vec d)), ENNReal.ofReal (shellWeight k a y) :=
    le_iSup_of_le x (le_iSup_of_le (Set.mem_univ _) le_rfl)
  calc
    _ ≤ ENNReal.ofReal R * shellSize γ k Set.univ a := by
      rw [shellSize, ← mul_assoc, he, one_mul]
      exact hw
    _ ≤ _ := mul_le_mul_right h _

private theorem local_shellBounds {γ A : ℝ} {k : ℤ} {a : ShellField d}
    (hA : 0 ≤ A) (ha : shellSize γ k Set.univ a ≤ ENNReal.ofReal A) (l : ℤ) :
    let R := (3 : ℝ) ^ (γ * (k : ℝ)) * A
    (∀ z : Vec d, Cutoff.localCubeControl l (ShellField.translate z a) ≤ R) ∧
    (∀ z : Vec d, localCubeDerivNorm l (ShellField.translate z a) ≤ (3 : ℝ) ^ (-k) * R) ∧
    ∀ z : Vec d, localCubeSecondDerivNorm l (ShellField.translate z a) ≤ (3 : ℝ) ^ (-(2 * k)) * R := by
  intro R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have H (x : Vec d) := shellWeight_le_of_shellSize_univ hA ha x
  have hD (x : Vec d) : 0 ≤ matrixDerivativeNorm (a.deriv x) :=
    matrixDerivativeNorm_nonneg _
  have hD₂ (x : Vec d) : 0 ≤ matrixSecondDerivativeNorm (a.secondDeriv x) :=
    matrixSecondDerivativeNorm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply localCubeControl_le_of_forall _ _ hR
    intro x _
    rw [ShellField.translate_apply]
    have h := H (x + z)
    unfold shellWeight at h
    linarith only [h, mul_nonneg (zpow_nonneg three_pos.le k) (hD (x + z)),
      mul_nonneg (zpow_nonneg three_pos.le (2 * k)) (hD₂ (x + z))]
  · intro z
    apply localCubeDerivNorm_le_of_forall _ _ (by positivity)
    intro x _
    rw [ShellField.translate_deriv, zpow_neg, le_inv_mul_iff₀ (zpow_pos three_pos _)]
    have h := H (x + z)
    unfold shellWeight at h
    linarith only [h, matrixOperatorNorm_nonneg (a (x + z)),
      mul_nonneg (zpow_nonneg three_pos.le (2 * k)) (hD₂ (x + z))]
  · intro z
    apply localCubeSecondDerivNorm_le_of_forall _ _ (by positivity)
    intro x _
    rw [ShellField.translate_secondDeriv, zpow_neg, le_inv_mul_iff₀ (zpow_pos three_pos _)]
    have h := H (x + z)
    unfold shellWeight at h
    linarith only [h, matrixOperatorNorm_nonneg (a (x + z)),
      mul_nonneg (zpow_nonneg three_pos.le k) (hD (x + z))]

private theorem gradInnerE_le_of_shellSize (M : ABKModel d) (k : ℤ) (ω : Cutoff.CutoffSample d)
    {A : ℝ} (hA : 0 ≤ A)
    (hω : ∀ l : ℤ, shellSize M.gamma l Set.univ (ω.val l) ≤ ENNReal.ofReal A) :
    gradInnerE M k ω ≤ ENNReal.ofReal (geomTailConst (3 / 4) * A) := by
  rw [gradInnerE_eq_wsumE, wsumE]
  let r : ℝ := (3 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg three_pos.le _
  have hr₁ : r < 1 := three_rpow_neg_lt_one (by norm_num)
  calc
    _ ≤ ∑' p : ℕ, ENNReal.ofReal (r ^ p * A) := by
      refine ENNReal.tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal ?_
      let l : ℤ := k + p
      let g := M.gamma
      obtain ⟨_, hD, hD₂⟩ := local_shellBounds hA (hω l) k
      have h₁ : localCubeDerivNorm k (ω.val l) ≤
          (3 : ℝ) ^ (-l) * ((3 : ℝ) ^ (g * (l : ℝ)) * A) := by
        simpa only [ShellField.translate_zero] using hD 0
      have h₂ : localCubeSecondDerivNorm k (ω.val l) ≤
          (3 : ℝ) ^ (-(2 * l)) * ((3 : ℝ) ^ (g * (l : ℝ)) * A) := by
        simpa only [ShellField.translate_zero] using hD₂ 0
      change (3 : ℝ) ^ ((2 - g) * (k : ℝ)) * shellW1InfGradNorm k (ω.val l) ≤ _
      rw [shellW1InfGradNorm_def, mul_max_of_nonneg _ _ (by positivity)]
      apply max_le
      · refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
          ← Real.rpow_add three_pos, ← Real.rpow_mul_natCast three_pos.le]
        apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) _) hA
        push_cast
        dsimp [l, g, r]
        push_cast
        have hγ := three_quarters_le_gradRate M
        nlinarith only [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) p)]
      · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (by positivity)).trans ?_
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_intCast, ← Real.rpow_intCast,
          ← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
          ← Real.rpow_mul_natCast three_pos.le]
        apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) _) hA
        push_cast
        dsimp [l, g, r]
        push_cast
        have hγ := three_quarters_le_gradRate M
        nlinarith only [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) p)]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one hr hr₁).mul_right A), tsum_mul_right,
        tsum_geometric_of_lt_one hr hr₁]
      rfl

private theorem hessDown_le_of_shellSize (M : ABKModel d) (k : ℤ) (p : ℕ)
    (ω : Cutoff.CutoffSample d) {A : ℝ} (hA : 0 ≤ A)
    (hω : ∀ l : ℤ, shellSize M.gamma l Set.univ (ω.val l) ≤ ENNReal.ofReal A) :
    ENNReal.ofReal (hessDown M k p ω) ≤ ENNReal.ofReal A := by
  let l : ℤ := k - p
  let g := M.gamma
  apply ENNReal.ofReal_le_ofReal
  change scoreG1b M k l ω ≤ A
  unfold scoreG1b
  refine fmax_le hA fun y _ ↦ ?_
  unfold atomG1b
  apply (le_div_iff₀' (by positivity : 0 < (3 : ℝ) ^ ((2 - g) * (l : ℝ)))).1
  obtain ⟨hV, hD, hD₂⟩ := local_shellBounds hA (hω l) l
  let x := triadicLatticePoint l y
  change shellW2InfNormAt x l (ω.val l) ≤ _
  have hR : A / (3 : ℝ) ^ ((2 - g) * (l : ℝ)) =
      (3 : ℝ) ^ (-(2 * l : ℤ)) * ((3 : ℝ) ^ (g * (l : ℝ)) * A) := by
    rw [div_eq_inv_mul, ← Real.rpow_neg (by norm_num), ← mul_assoc, ← Real.rpow_intCast,
      ← Real.rpow_add three_pos]
    push_cast
    congr 2
    ring
  rw [hR, shellW2InfNormAt, shellW1InfGradNorm_def]
  refine max_le (max_le (hD₂ x) ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (hD x) (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 2
    omega
  · refine (mul_le_mul_of_nonneg_left (hV x) (by positivity)).trans_eq ?_
    rw [neg_mul]

/-- The two shell sums in the ℓ¹ annular decomposition have uniform deterministic bounds. -/
theorem annular_shell_terms_le_of_shellSize (M : ABKModel d)
    (s : {s : ℝ // 0 < s}) (k : ℤ) (ω : Cutoff.CutoffSample d)
    {A : ℝ} (hA : 0 ≤ A)
    (hω : ∀ l : ℤ, shellSize M.gamma l Set.univ (ω.val l) ≤ ENNReal.ofReal A) :
    let pref := (Real.sqrt (Disorder.cstar M))⁻¹ * (s : ℝ)⁻¹ * Real.sqrt M.gamma
    dTwo M s k ω + dThree M s k ω ≤ ENNReal.ofReal
      (pref * ((geomTailConst (3 / 4) + (3 : ℝ) ^ ((s : ℝ) / 4) *
        geomTailConst ((s : ℝ) / 4) ^ 2) * A)) := by
  intro pref
  let α : ℝ := (s : ℝ) / 4
  have hα : 0 < α := div_pos s.property (by norm_num)
  let r : ℝ := (3 : ℝ) ^ (-α)
  have hr : 0 ≤ r := Real.rpow_nonneg three_pos.le _
  have hr₁ : r < 1 := three_rpow_neg_lt_one hα
  have hc : 0 ≤ geomTailConst α := (geomTailConst_pos hα).le
  have h₃ : hessInnerE M α k ω ≤ ENNReal.ofReal
      ((3 : ℝ) ^ α * geomTailConst α ^ 2 * A) := by
    refine (hessInnerE_le_swap M hα k ω).trans ?_
    have hsum : wsumE (fun q ↦ hessDown M k q) (stepThreeWeight α) ω ≤
        ENNReal.ofReal (geomTailConst α * A) := by
      unfold wsumE
      calc
        _ ≤ ∑' p : ℕ, ENNReal.ofReal (r ^ p * A) := by
          refine ENNReal.tsum_le_tsum fun p ↦ ?_
          rw [ENNReal.ofReal_mul (stepThreeWeight_nonneg _ _),
            ENNReal.ofReal_mul (pow_nonneg hr _)]
          rw [← Real.rpow_mul_natCast three_pos.le, stepThreeWeight, neg_mul]
          exact mul_le_mul_right (hessDown_le_of_shellSize M k p ω hA hω) _
        _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one hr hr₁).mul_right A), tsum_mul_right,
            tsum_geometric_of_lt_one hr hr₁]
          rfl
    refine (mul_le_mul_right hsum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hpref : 0 ≤ pref :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_nonneg.mpr s.property.le)) (Real.sqrt_nonneg _)
  have hc₂ := (geomTailConst_pos (show (0 : ℝ) < 3 / 4 by norm_num)).le
  refine (add_le_add le_rfl (dThree_le_ofReal_mul_hessInnerE M s k ω)).trans ?_
  rw [dTwo_eq_ofReal_mul_gradInnerE, ← mul_add, ENNReal.ofReal_mul hpref, add_mul,
    ENNReal.ofReal_add (mul_nonneg hc₂ hA) (by positivity)]
  exact mul_le_mul_right (add_le_add (gradInnerE_le_of_shellSize M k ω hA hω) h₃) _

end QuenchedIntermittency
