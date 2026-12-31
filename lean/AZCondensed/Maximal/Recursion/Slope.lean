module

public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.coeffField
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section5.Support.HolderGauge
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Prelim.LocalCube2.Pythagoras
import AZCondensed.Prelim.Cubes.Geometry

/-! # Slope and oscillation on a child cube

The deterministic use of the two localized-regularity inequalities, with the
same witness for the parent cube. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section5.Support Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- A child cube is contained in the interior parent cube. -/
theorem restriction_childCube_subset_inner {y z : Vec d} {i j : ℤ}
    (hz : z ∈ cube y (j - 2)) (hi : i ≤ j - 2) :
    cube z i ⊆ cube y (j - 1) := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hz hx ⊢
  have hscale : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (j - 2) :=
    zpow_le_zpow_right₀ (by norm_num) hi
  have h3 : (3 : ℝ) ^ (j - 1) = 3 * (3 : ℝ) ^ (j - 2) := by
    rw [show j - 1 = 1 + (j - 2) by omega, zpow_add₀ (by norm_num)]
    norm_num
  intro k
  calc
    |x k - y k| = |(x k - z k) + (z k - y k)| := by congr 1; ring
    _ ≤ |x k - z k| + |z k - y k| := abs_add_le _ _
    _ < (1 / 2) * (3 : ℝ) ^ (j - 1) := by
      rw [h3]
      have hp : (0 : ℝ) < 3 ^ (j - 2) := by positivity
      linarith only [hx k, hz k, hscale, hp]

private theorem inner_mem_parent {y x : Vec d} {j : ℤ} (hx : x ∈ cube y (j - 1)) :
    x ∈ cube y j := by
  rw [Prelim.mem_cube_iff_coord] at hx ⊢
  have hs : (3 : ℝ) ^ (j - 1) ≤ (3 : ℝ) ^ j :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  intro k
  linarith [hx k]

/-- The maximum-norm diameter is bounded by the side length. -/
theorem restriction_norm_sub_le_child_scale {z x x' : Vec d} {i : ℤ}
    (hx : x ∈ cube z i) (hx' : x' ∈ cube z i) : ‖x - x'‖ ≤ (3 : ℝ) ^ i := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rw [Prelim.mem_cube_iff_coord] at hx hx'
  intro k
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  calc
    |x k - x' k| = |(x k - z k) + -(x' k - z k)| := by congr 1; ring
    _ ≤ |x k - z k| + |-(x' k - z k)| := abs_add_le _ _
    _ ≤ (3 : ℝ) ^ i := by rw [abs_neg]; linarith [hx k, hx' k]

private theorem affineSlope_le_oscillation (z : Vec d) (i : ℤ) (u : Vec d → ℝ)
    (hu : MemLp u 2 (volume.restrict (cube z i))) :
    vecNorm (affineSlope z i u) ≤ Real.sqrt 12 * oscillationScaled i (cube z i) u := by
  have hf := (Prelim.affineMinimizerPair_cube_formula z i u hu).2.1
  have hfit : affineSlope z i u = (affineMinimizerPair (cube z i) u).2 := by
    funext k
    rw [hf k]
    change 12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ x in cube z i, u x * (x k - z k)) =
      12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ x in cube z i, (x k - z k) * u x)
    simp only [mul_comm (u _) (_ - _)]
  obtain ⟨hp, hp'⟩ := Prelim.oscillationScaled_sq_eq_excess_add_affine z i u hu
  have hsq := hp.trans hp'
  change oscillationScaled i (cube z i) u ^ 2 = affineExcessScaled i (cube z i) u ^ 2 +
    vecNormSq (affineMinimizerPair (cube z i) u).2 / 12 at hsq
  rw [← hfit, ← vecNorm_sq_eq_vecNormSq] at hsq
  have hs : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hnon := oscillationScaled_nonneg i (cube z i) u
  nlinarith [sq_nonneg (affineExcessScaled i (cube z i) u), vecNorm_nonneg (affineSlope z i u),
    mul_nonneg (Real.sqrt_nonneg 12) hnon, sq_nonneg (vecNorm (affineSlope z i u) -
      Real.sqrt 12 * oscillationScaled i (cube z i) u)]

private theorem restriction_slope_bound (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ (γ : ℝ), 0 < γ → γ ≤ 1 / 9 → ∀ (y z : Vec d) (j i : ℤ),
      z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
      ∀ (D : ℝ), 1 ≤ D → ∀ (u : H1Function (cube y j)),
        (∀ x ∈ cube y (j - 1), ∀ l : ℤ, l ≤ j - 1 →
          oscillationScaled l (cube x l) u.toFun ≤
            C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D) →
        (∀ x ∈ cube y (j - 1), ∀ x' ∈ cube y (j - 1), ∀ l : ℤ, l ≤ j - 1 →
          ‖x - x'‖ ≤ (3 : ℝ) ^ l →
          (3 : ℝ) ^ (-(l : ℝ) / 2) *
            |shrinkingAverageLimit u.toFun x - shrinkingAverageLimit u.toFun x'| ≤
              C₀ * ‖x - x'‖ ^ (1 / 2 : ℝ) *
                (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D) →
        ENNReal.ofReal (vecNorm (affineSlope z i u.toFun)) +
          (⨆ l : {l : ℤ // i ≤ l ∧ l < j},
            ENNReal.ofReal (oscillationScaled l.1 (cube z l.1) u.toFun)) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2)) *
            holderSeminormOn (cube z i) (1 / 2) (shrinkingAverageLimit u.toFun) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D) := by
  let C := 6 * C₀
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro γ hγ hγmax y z j i hz hgap D hD u hosc hpoint
  have hlog : Real.logb 3 γ ≤ -2 := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hγ).2
    rw [Real.rpow_neg (by norm_num : 0 ≤ (3 : ℝ)), show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
    exact hγmax
  have hh : 2 ≤ blockLength γ := by
    rw [blockLength, Int.le_ceil_iff]
    rw [abs_of_nonpos (by linarith : Real.logb 3 γ ≤ 0)]
    norm_num
    linarith
  have hi : i ≤ j - 2 := by omega
  have hV := restriction_childCube_subset_inner hz hi
  have hz' : z ∈ cube y (j - 1) := by
    apply hV
    rw [Prelim.mem_cube_iff_coord]
    intro k
    simp only [sub_self, abs_zero]
    positivity
  have hu := u.memL2.mono_measure (Measure.restrict_mono
    (fun x hx ↦ inner_mem_parent (hV hx)) le_rfl)
  let B := C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i)) * D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmono (l : ℤ) (hl : i ≤ l) :
      C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D ≤ B := by
    dsimp only [B]
    gcongr
    norm_cast
    omega
  have hosc' (l : ℤ) (hl : i ≤ l) (hl' : l < j) :
      oscillationScaled l (cube z l) u.toFun ≤ B :=
    (hosc z hz' l (by omega)).trans (hmono l hl)
  have hslope : vecNorm (affineSlope z i u.toFun) ≤ 4 * B := by
    have hs : Real.sqrt 12 ≤ 4 := by
      rw [Real.sqrt_le_iff]; norm_num
    calc
      _ ≤ Real.sqrt 12 * oscillationScaled i (cube z i) u.toFun := affineSlope_le_oscillation z i _ hu
      _ ≤ 4 * B := mul_le_mul hs (hosc' i le_rfl (by omega)) (oscillationScaled_nonneg ..) (by norm_num)
  have hh : holderSeminormOn (cube z i) (1 / 2) (shrinkingAverageLimit u.toFun) ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 2) * B) := by
    apply (holderSeminormOn_le_ofReal_iff (by positivity)).2
    intro x hx x' hx'
    have hp := hpoint x (hV hx) x' (hV hx') i (by omega) (restriction_norm_sub_le_child_scale hx hx')
    have hp' : (3 : ℝ) ^ (-(i : ℝ) / 2) * |shrinkingAverageLimit u.toFun x - shrinkingAverageLimit u.toFun x'| ≤
        ‖x - x'‖ ^ (1 / 2 : ℝ) * B := by
      calc
        _ ≤ _ := hp
        _ = ‖x - x'‖ ^ (1 / 2 : ℝ) *
            (C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - i)) * D) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono i le_rfl) (by positivity)
    rw [show (-(i : ℝ) / 2) = -((i : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : 0 ≤ (3 : ℝ)),
      ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hp'
    rw [Real.norm_eq_abs]
    convert hp' using 1; ring
  have hscale : (3 : ℝ) ^ (-(i : ℝ) / 2) * ((3 : ℝ) ^ ((i : ℝ) / 2) * B) = B := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : 0 < (3 : ℝ)),
      show -(i : ℝ) / 2 + (i : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  calc
    _ ≤ ENNReal.ofReal (4 * B) + ENNReal.ofReal B + ENNReal.ofReal B := by
      refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hslope) ?_) ?_
      · exact iSup_le fun l ↦ ENNReal.ofReal_le_ofReal (hosc' l.1 l.2.1 l.2.2)
      · rw [← hscale, ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ (-(i : ℝ) / 2))]
        gcongr
    _ = ENNReal.ofReal (6 * B) := by
      rw [← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_add (by positivity) hB]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B, C]
      simp only [← mul_assoc]
      have hgap' : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ j by omega))
      have hexp : C₀ * Real.sqrt γ * ((j : ℝ) - i) ≤ 6 * C₀ * Real.sqrt γ * ((j : ℝ) - i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg γ)) hgap'
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3 : ℝ)) hexp) (by positivity)) (by linarith)


/-- Equation (6.14). The slope, the intervening oscillations and the scaled child Hölder seminorm
obey the bound from the common localized-regularity witness. -/
theorem restriction_slope_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (localized_regularity : (d : ℕ) → 2 ≤ d → ∀ cstar : ℝ,
      (0 < cstar ∧ cstar ≤ 3 / 2) →
        ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (z : Vec d) (K : ℤ),
        let W := cube z (K + 1)
        ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
          Measurable D ∧
          (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
          ∀ᵐ ω ∂M.P.toMeasure.completion,
            1 ≤ D ω ∧
            ∀ L : ℤ, K ≤ L →
            ∀ (u : H1Function W) (g : VectorL2 W),
              IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
              let uCont := shrinkingAverageLimit u.toFun
              ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
              ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
                oscillationScaled i (cube x i) u.toFun ≤
                  C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
                (‖x - y‖ ≤ (3 : ℝ) ^ i →
                  (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                    C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                      (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (y : Vec d) (j : ℤ),
      let W := cube y j
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
          ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
          ∀ (z : Vec d) (i : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
          ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u g →
          ENNReal.ofReal (vecNorm (affineSlope z i u.toFun)) +
            (⨆ l : {l : ℤ // i ≤ l ∧ l < j},
              ENNReal.ofReal (oscillationScaled l.1 (cube z l.1) u.toFun)) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2)) *
              holderSeminormOn (cube z i) (1 / 2) (shrinkingAverageLimit u.toFun) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D ω) := by
  obtain ⟨C₀, γ₁, hC₀, hγ₁, _, hloc⟩ := localized_regularity d hd cstar hcstar
  obtain ⟨C₁, hC₁, hslope⟩ := restriction_slope_bound (d := d) C₀ hC₀
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left ..)
  refine ⟨C, min γ₁ (1 / 9), hC, by positivity, ?_⟩
  intro γ hγ hγ₀ M hM hR y j
  obtain ⟨K, rfl⟩ : ∃ K : ℤ, j = K + 1 := ⟨j - 1, by omega⟩
  obtain ⟨D, hm, hmoment, hD⟩ := hloc γ hγ (hγ₀.trans (min_le_left ..)) M hM hR y K
  let j := K + 1
  have heq : j - 1 = K := by dsimp [j]; omega
  refine ⟨D, hm, ?_, ?_⟩
  · refine (lintegral_mono_ae ?_).trans hmoment
    filter_upwards [hD] with ω hω
    apply ENNReal.rpow_le_rpow_of_exponent_le
    · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hω.1
    · exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  · filter_upwards [hD] with ω hω
    refine ⟨hω.1, ?_⟩
    intro z i hz hi u g hu
    have h := (hω.2 j (by omega) u g hu).2.2
    have hs := hslope γ hγ (hγ₀.trans (min_le_right ..)) y z j i hz hi (D ω) hω.1 u
      (by simp only [heq]; exact fun x hx l hl ↦ (h x hx x hx l hl).1)
      (by simp only [heq]; exact fun x hx x' hx' l hl ↦ (h x hx x' hx' l hl).2)
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog : Real.logb 3 γ < 0 := Real.logb_neg (by norm_num) hγ
      ((hγ₀.trans (min_le_right ..)).trans_lt (by norm_num))
    have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 hlog.ne))
    have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ j by omega))
    gcongr <;> first | exact le_max_right .. | linarith [hω.1]

end AZCondensed.Maximal
