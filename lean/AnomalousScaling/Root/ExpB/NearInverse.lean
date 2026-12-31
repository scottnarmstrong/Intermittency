module

public import AnomalousScaling.Root.Near.Family
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.ExpB.Ellipticity
import AnomalousScaling.Root.ExpB.NearBelow
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Field
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # Pointwise inverse ellipticity below the root

The cubic bound for the square-root cost of a near cube in AZ §7, lines 328–334.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem root_bigCube_shift_skew {d : ℕ} (V : Window d) (ν : ℝ) (L : ℤ)
    (ω : ℤ → ShellField d) :
    let H := volumeAverageMat V.bigCube (fun y ↦ coeffField ν L ω y - coeffField ν V.scale ω y)
    matTranspose H = -H := by
  intro H
  ext i j
  change (volume V.bigCube).toReal⁻¹ *
      (∫ y in V.bigCube, (coeffField ν L ω y j i - coeffField ν V.scale ω y j i)) =
    -((volume V.bigCube).toReal⁻¹ *
      (∫ y in V.bigCube, (coeffField ν L ω y i j - coeffField ν V.scale ω y i j)))
  rw [← mul_neg, ← integral_neg]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  linarith only [coeffField_add_swap ν L ω y i j, coeffField_add_swap ν V.scale ω y i j]

/-- The below-root square-root cost of a near triadic cube is bounded by the cubic in the
outside perturbation size and the canonical plus error. -/
theorem root_nearBelow_inverseEllipticity_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ (γ : ℝ) (σbar : ℤ → ℝ) (V : Window d),
      0 < σbar V.scale → ∀ (cV L l : ℤ), l < V.scale → σbar l ≤ 2 * σbar V.scale →
        ∀ (z : Fin d → ℤ) (r : ℝ), 0 ≤ r → ∀ (ω : ℤ → ShellField d),
          let x : Vec d := (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)
          V.IsNear (rotCube (V.rot : Mat d) x l) →
          let B := ENNReal.ofReal ((σbar V.scale)⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ))) *
            V.radius γ (fun y ↦ coeffField ν L ω y - coeffField ν cV ω y)
          let E := canonicalError ν γ σbar V cV .plus s₀ r ω
          ENNReal.ofReal (Real.sqrt (σbar l *
            (lowerEllipticity (1 / 8) (.finite 2) (V.rot : Mat d) x l (coeffField ν L ω))⁻¹)) ≤
            2 + ENNReal.ofReal (C * (3 : ℝ) ^ (s₀ * ((V.scale - l : ℤ) : ℝ))) *
              (1 + B + E) ^ 2 * (B + E) := by
  obtain ⟨C₀, hC₀, hnear₀⟩ := root_near_error d hd hs₀ hs₀'
  obtain ⟨D, hD, hplus⟩ := root_homogErrorS_le_plus_family (d := d) hs₀ hs₀'
  refine ⟨2 * D * C₀, by positivity, ?_⟩
  intro ν hν γ σbar V hσ cV L l hl hσl z r hr ω x hnear B E
  let R : Mat d := V.rot
  let a : CoeffField d := coeffField ν L ω
  let H := volumeAverageMat V.bigCube (fun y ↦ coeffField ν L ω y - coeffField ν V.scale ω y)
  let b : CoeffField d := fun y ↦ a y - H
  let g : ℝ := (3 : ℝ) ^ (s₀ * ((V.scale - l : ℤ) : ℝ))
  have hg : 0 ≤ g := Real.rpow_nonneg three_pos.le _
  have hH : matTranspose H = -H := root_bigCube_shift_skew V ν L ω
  have hU := (rotCube_isDomain V.rot.2 x l).2.1
  have ha := coeffField_isUniformlyElliptic hν L ω hU
  let : IsFiniteMeasure (volume.restrict (rotCube R x l)) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hb : IsUniformlyElliptic (rotCube R x l) b := by
    have hneg : matTranspose (-H) = -(-H) := by
      change (-H).transpose = -(-H)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg hH
    simpa only [b, a, sub_eq_add_neg] using ha.add_constant_skew hneg
  have hshift := e_root_lambda V.rot.2 ha hH hσ
  let A := (lowerEllipticity (1 / 8) (.finite 2) R x l a)⁻¹
  have hA : 0 ≤ A := by
    apply inv_nonneg.mpr
    unfold lowerEllipticity
    exact lambdaSq_nonneg _ _ (by norm_num) (by norm_num)
  let e := homogErrorS (1 / 8) R x l b (σbar V.scale)
  have he : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have hsqrt : Real.sqrt (σbar l * A) ≤ 2 + 2 * e := by
    apply (Real.sqrt_le_left (by positivity)).2
    have h1 := mul_le_mul_of_nonneg_right hσl hA
    have h2 : σbar V.scale * A ≤ 2 * (1 + e) ^ 2 := hshift.1.le.trans hshift.2
    nlinarith only [h1, h2]
  obtain ⟨hSum, _, _, hE⟩ := hnear₀ ν γ hν σbar V hσ cV .plus (by decide)
    s₀ (Or.inr rfl) L ω H hH (σbar V.scale) 0 hσ
    (by rw [div_self hσ.ne', sub_self, abs_zero]) (by norm_num)
  have hE₀ := canonicalError_mono_radius ν γ σbar V cV .plus s₀ hr ω
  have hE' : ENNReal.ofReal (V.error .plus s₀ b (σbar V.scale)) ≤
      ENNReal.ofReal C₀ * (1 + B + E) ^ 2 * (B + E) := by
    have hθ : (σbar V.scale)⁻¹ * matrixOperatorNorm
        (H - volumeAverageMat V.bigCube
          (fun y ↦ coeffField ν L ω y - coeffField ν V.scale ω y)) = 0 := by
      simp only [H, sub_self, matrixOperatorNorm, map_zero, norm_zero, mul_zero]
    rw [hθ, add_zero, mul_one, add_zero, mul_zero, ENNReal.ofReal_zero, add_zero] at hE
    refine hE.trans ?_
    gcongr
  have hf := hplus V l hl z hnear b hb (σbar V.scale) hσ hSum
  change ENNReal.ofReal (Real.sqrt (σbar l * A)) ≤ _
  refine (ENNReal.ofReal_le_ofReal (hsqrt.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hf zero_le_two) 2))).trans ?_
  have hcoeff : 0 ≤ 2 * D * g := by positivity
  have hfamily : 0 ≤ V.error .plus s₀ b (σbar V.scale) := Real.sqrt_nonneg _
  rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_add zero_le_two (mul_nonneg hcoeff hfamily),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hcoeff]
  refine add_le_add_right (le_trans (mul_le_mul_right hE' _) ?_) 2
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hcoeff]
  rw [show (2 * D * g) * C₀ = (2 * D * C₀) * g by ring]

end AnomalousScaling.Root
