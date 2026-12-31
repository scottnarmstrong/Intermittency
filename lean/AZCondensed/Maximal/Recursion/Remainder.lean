module

public import AZCondensed.Maximal.Recursion.Drift
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.Section4.Support.AffineExcess
import AZCondensed.Maximal.Recursion.Budget
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Prelim.Cubes.Geometry

/-! # The bound for the affine-solution remainder budget -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Maximal

/-- Lemma 6.2 (budget). The remainder has budget controlled by the parent regularity variable times
the sum of scale decay and the local error. -/
theorem restriction_remainder_budget_le_of_inputs (d : ℕ) (cstar : ℝ)
    (hcstar : 0 < cstar) (hcstar' : cstar ≤ 3 / 2)
    (affine_data_bounds :
        ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
          IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
          ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
          let W := cube y j
          let F := harmonicCubeFun M y j ω ξ
          ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
            ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
          oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
            C * Book.Ch02.vecNorm ξ *
              min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (sizeDelta_le_of_cube_subset :
        ∃ J : ℕ, 64 ≤ J ∧
        ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
        ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (z y : Vec d) (k j : ℤ) (g : Vec d → Vec d),
          cube z k ⊆ cube y j →
          sizeDelta M k (cube z k) g ≤
            ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
              (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ∧
          ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
              (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ≤
            ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - k : ℤ) : ℝ))) *
              sizeDelta M j (cube y j) g)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
    ∀ (ω : ℤ → ShellField d) (D : ℝ), 1 ≤ D →
    ∀ (u : H1Function (cube y j)) (g : VectorL2 (cube y j)),
      IsNormalizedPair M j (cube y j) (coeffField M.nu j ω) u g →
      let V := cube z i
      let g' := restrictionForcing M i j V ω u.toFun g
      let X := restrictionErrorSum M z i j ω
      let ξ := affineSlope z i u.toFun
      let v := harmonicCubeFun M z i ω ξ
      let B := ENNReal.ofReal (C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i)) * D)
      let A := ENNReal.ofReal ((3 : ℝ) ^ (-((j : ℝ) - i) / 4))
      (ENNReal.ofReal (vecNorm ξ) +
        (⨆ l : {l : ℤ // i ≤ l ∧ l < j},
          ENNReal.ofReal (oscillationScaled l.1 (cube z l.1) u.toFun)) +
        ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2)) *
          holderSeminormOn V (1 / 2) (shrinkingAverageLimit u.toFun) ≤ B) →
      sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤ B * X →
      ENNReal.ofReal (affineExcessScaled i V u.toFun) ≤ B * (A + X) →
      ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D) * (A + X) := by
  obtain ⟨C₁, hC₁, γ₁, hγ₁, haff⟩ := affine_data_bounds
  obtain ⟨_, _, hdesc⟩ := sizeDelta_le_of_cube_subset
  obtain ⟨_, γ₂, _, hγ₂, hγ₂', hdesc⟩ := hdesc cstar hcstar hcstar'
  let C := (C₁ + 2) * C₀ + 2 + C₀
  have hC : 0 < C := by dsimp [C]; positivity
  have h₀C : C₀ ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, min γ₁ (min γ₂ (1 / 9)), hC, by positivity, ?_⟩
  intro γ hγ hγmax M hM hR y z j i hz hi ω D hD u g hu V g' X ξ v B A hslope hdrift hexcess
  have hγ₂a := hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγquarter := hγ₂a.trans hγ₂'
  have hγ9 := hγmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : Real.logb 3 γ ≤ -2 := by
    refine (Real.logb_le_iff_le_rpow (by norm_num) hγ).2 ?_
    rw [Real.rpow_neg (by norm_num : 0 ≤ (3 : ℝ)), show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
    exact hγ9
  have hh : 2 ≤ blockLength γ := by
    rw [blockLength, Int.le_ceil_iff, abs_of_nonpos (by linarith : Real.logb 3 γ ≤ 0)]
    norm_num
    linarith
  have hv : V ⊆ cube y j := by
    refine (restriction_childCube_subset_inner hz (by omega : i ≤ j - 2)).trans ?_
    intro x hx
    rw [Prelim.mem_cube_iff_coord] at hx ⊢
    intro l
    exact (hx l).trans_le (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) (by omega : j - 1 ≤ j)) (by norm_num))
  have hδchild : sizeDelta M i V g ≤ 2 * A := by
    obtain ⟨h₁, h₂⟩ := hdesc γ hγ hγ₂a M hM hR z y i j g hv
    have hδ : sizeDelta M j (cube y j) g ≤ 1 := le_add_self.trans hu.2
    have he : (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - i : ℤ) : ℝ)) ≤
        (3 : ℝ) ^ (-((j : ℝ) - i) / 4) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ j by omega))
      nlinarith only [mul_nonneg hgap (sub_nonneg.mpr hγquarter)]
    refine h₁.trans (h₂.trans ?_)
    refine (mul_le_mul_right hδ _).trans ?_
    rw [mul_one]
    dsimp only [A]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by norm_num))
  have hs : ENNReal.ofReal (vecNorm ξ) ≤ B := le_self_add.trans (le_self_add.trans hslope)
  have hX : ENNReal.ofReal
      (homogenizationError z i (1 / 16) (coeffField M.nu i ω) (sigmaBar M i)) ≤ X := by
    unfold X restrictionErrorSum
    exact le_add_self.trans le_self_add
  have hvdef : ENNReal.ofReal (oscillationScaled i V (fun x ↦ v x - vecDot ξ x)) ≤
      ENNReal.ofReal C₁ * B * X := by
    refine (ENNReal.ofReal_le_ofReal
      (haff γ M hM hR hγ (hγmax.trans (min_le_left _ _)) z i ξ ω).2).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC₁.le (vecNorm_nonneg ξ)), ENNReal.ofReal_mul hC₁.le]
    refine (mul_le_mul_left (mul_le_mul_right hs _) _).trans ?_
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (min_le_right ..)).trans hX) _
  have hsplit := restriction_budget_split M z i u.toFun v g g'
    (u.memL2.mono_measure (Measure.restrict_mono hv le_rfl)) (harmonicCubeFun_memLp M z i ω ξ)
  calc
    _ ≤ B * (A + X) + ENNReal.ofReal C₁ * B * X + 2 * A + B * X :=
      hsplit.trans (add_le_add (add_le_add (add_le_add hexcess hvdef) hδchild) hdrift)
    _ ≤ B * (A + X) + ENNReal.ofReal C₁ * B * (A + X) + 2 * (A + X) + B * (A + X) := by
      have hAX : A ≤ A + X := le_self_add
      have hXA : X ≤ A + X := le_add_self
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right hXA _))
        (mul_le_mul_right hAX _)) (mul_le_mul_right hXA _)
    _ = ((ENNReal.ofReal C₁ + 2) * B + 2) * (A + X) := by ring
    _ ≤ _ := by
      apply (fun h ↦ mul_le_mul_left h (A + X))
      dsimp only [B]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add hC₁.le (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      have hB : 0 ≤ (C₁ + 2) * (C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i)) * D) := by positivity
      rw [← ENNReal.ofReal_add hB (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      let P := (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D
      have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ j by omega))
      have hP : 1 ≤ P :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity)) hD
      have hb : (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i)) * D ≤ P :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀C (Real.sqrt_nonneg _)) hgap))
          (by linarith)
      calc
        _ = ((C₁ + 2) * C₀) * ((3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i)) * D) + 2 := by ring
        _ ≤ ((C₁ + 2) * C₀) * P + 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hb
            (mul_nonneg (by linarith : 0 ≤ C₁ + 2) hC₀.le)) le_rfl
        _ ≤ C * P := by
          have hp : 2 ≤ 2 * P := by linarith
          have he : 0 ≤ C₀ * P := by positivity
          dsimp only [C]
          nlinarith only [hp, he]
        _ = _ := by dsimp [P]; ring

end AZCondensed.Maximal
