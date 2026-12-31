module

public import AnomalousScaling.Root.CountA.Dilution
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Weighted.TransferB.Fields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Good upper rows

The diluted near error in `sections/07-root.tex:388–395` remains below
half the threshold unless the shell column is larger than a geometric
function of the distance above the child scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal NNReal

namespace AnomalousScaling.Root

private theorem countA_band_fourth_power (x : ℝ) :
    (3 : ℝ) ^ (-(1 / 32 : ℝ) * x) * ((3 : ℝ) ^ ((1 / 128 : ℝ) * x)) ^ 4 = 1 := by
  rw [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
  rw [show -(1 / 32 : ℝ) * x + 1 / 128 * x * (4 : ℕ) = 0 by push_cast; ring,
    Real.rpow_zero]

private theorem countA_near_algebra {C t L θ b e ϑ : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hL : 1 ≤ L) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hθL : θ ≤ t * L) (hbL : b ≤ t * L) (heL : e ≤ t * L)
    (hϑL : ϑ ≤ t * L) :
    C * (1 + θ) * (1 + b + e) ^ 2 * (b + e) + C * (θ + ϑ) ≤ 38 * C * t * L ^ 4 := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have htL : t * L ≤ L := mul_le_of_le_one_left hL₀ ht'
  have hsum : b + e ≤ 2 * t * L := by linarith only [hbL, heL]
  have h1 : 1 + θ ≤ 2 * L := by linarith only [hθL, htL, hL]
  have h2 : (1 + b + e) ^ 2 ≤ (3 * L) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hb, he]) (by linarith only [hbL, heL, htL, hL]) 2
  have h3 : C * (1 + θ) * (1 + b + e) ^ 2 * (b + e) ≤
      C * (2 * L) * (3 * L) ^ 2 * (2 * t * L) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (sq_nonneg _)
      (by positivity)) hsum (add_nonneg hb he) (by positivity)
  have h4 : C * (θ + ϑ) ≤ C * (2 * t * L) :=
    mul_le_mul_of_nonneg_left (by linarith only [hθL, hϑL]) hC
  have hLL : L ≤ L ^ 4 := le_self_pow₀ hL (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left hLL (show 0 ≤ 2 * C * t by positivity)
  linear_combination h3 + h4 + h5

/-- A row of the band is good if the far part stays below half the threshold
and the child and cutoff perturbations obey the indicated scale-dependent
bounds. -/
theorem exists_countA_band_row_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ Cfar Cnear : ℝ, 1 ≤ Cfar ∧ 1 ≤ Cnear ∧
      ∀ {ν γ ε₀ t : ℝ}, 0 < ν → 0 < t → t ≤ 1 → 76 * Cfar * Cnear * t ≤ ε₀ →
      ∀ (σbar : ℤ → ℝ) (T : Finset ℤ) (V : Window d), V.scale ∈ T → 0 < σbar V.scale →
      ∀ (z : Vec d) {i l₀ c₀ : ℤ}, V.scale + 2 ≤ i → 0 < σbar i →
      ∀ (ω : ℤ → ShellField d) (ϑ : ℝ),
      |σbar i / σbar V.scale - 1| ≤ ϑ → ϑ ≤ 1 / 4 → ϑ ≤ t →
      let H := volumeAverageMat (rotCube (V.rot : Mat d) (pathCentre T i z) i) (shellBand ω i c₀)
      let L := (3 : ℝ) ^ ((1 / 128 : ℝ) * ((i : ℝ) - V.scale))
      (σbar V.scale)⁻¹ * matrixOperatorNorm
        (H - volumeAverageMat V.bigCube (shellBand ω V.scale c₀)) ≤ t * L →
      ENNReal.ofReal ((σbar V.scale)⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ))) *
        V.radius γ (shellBand ω l₀ c₀) ≤ ENNReal.ofReal (t * L) →
      canonicalError ν γ σbar V l₀ .plus (1 / 32) 0 ω ≤ ENNReal.ofReal t →
      countA_farError ν (σbar i) T V z i c₀ ω ≤ ENNReal.ofReal (ε₀ / (2 * Cfar)) →
      pathError ν σbar T (V.rot : Mat d) ω z i c₀ ≤ ε₀ := by
  obtain ⟨Cfar, hCfar, hdil⟩ := exists_countA_band_dilution d hd
  obtain ⟨Cnear, hCnear, hnear⟩ := root_near_error d hd (s₀ := 1 / 32) (by norm_num) le_rfl
  have hCf : 1 ≤ (Cfar : ℝ) := by exact_mod_cast hCfar
  refine ⟨Cfar, Cnear, hCf, hCnear, ?_⟩
  intro ν γ ε₀ t hν ht ht' hε σbar T V hT hσc z i l₀ c₀ hi hσi ω ϑ hϑ hϑ' hϑt H L
    hθ hB hE hF
  let Q := rotCube (V.rot : Mat d) (pathCentre T i z) i
  let a : CoeffField d := fun y ↦ coeffField ν c₀ ω y - H
  let θ := (σbar V.scale)⁻¹ * matrixOperatorNorm
    (H - volumeAverageMat V.bigCube (shellBand ω V.scale c₀))
  let B := ENNReal.ofReal ((σbar V.scale)⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ))) *
    V.radius γ (shellBand ω l₀ c₀)
  let E := canonicalError ν γ σbar V l₀ .pl (1 / 32) 0 ω
  let F := countA_farError ν (σbar i) T V z i c₀ ω
  have hL : 1 ≤ L := by
    refine Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) ?_)
    exact sub_nonneg.2 (by exact_mod_cast (show V.scale ≤ i by omega))
  have hlt : 0 ≤ t * L := mul_nonneg ht.le (zero_le_one.trans hL)
  have hE' : E ≤ ENNReal.ofReal (t * L) :=
    (canonicalError_pl_le_plus ν γ σbar V l₀ _ _ ω).trans
      (hE.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ht.le hL)))
  have hb₀ : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  have he₀ : E ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE'
  have hθ₀ : 0 ≤ θ := mul_nonneg (inv_nonneg.2 hσc.le) (matrixOperatorNorm_nonneg _)
  have hϑ₀ : 0 ≤ ϑ := (abs_nonneg _).trans hϑ
  have hQ := rotCube_isDomain V.rot.2 (pathCentre T i z) i
  have hHs : matTranspose H = -H := matTranspose_volumeAverageMat_of_skew hQ.1.measurableSet
    (fun x _ ↦ matTranspose_shellBand ω i c₀ x)
  have hDiff (j : ℤ) : (fun y ↦ coeffField ν c₀ ω y - coeffField ν j ω y) = shellBand ω j c₀ := by
    funext y
    rw [coeffField_eq_add_shellBand ν ω j c₀ y, add_sub_cancel_left]
  have hNr := (hnear ν γ hν σbar V hσc l₀ .pl (by decide) (1 / 32) (Or.inl rfl)
    c₀ ω H hHs (σbar i) ϑ hσi hϑ hϑ').2.2.2
  rw [hDiff V.scale, hDiff l₀] at hNr
  change ENNReal.ofReal (V.error .pl (1 / 32) a (σbar i)) ≤
    ENNReal.ofReal (Cnear * (1 + θ)) * (1 + B + E) ^ 2 * (B + E) +
      ENNReal.ofReal (Cnear * (θ + ϑ)) at hNr
  have hbL : B.toReal ≤ t * L := ENNReal.toReal_le_of_le_ofReal hlt hB
  have heL : E.toReal ≤ t * L := ENNReal.toReal_le_of_le_ofReal hlt hE'
  have hnear' : ENNReal.ofReal (V.error .pl (1 / 32) a (σbar i)) ≤
      ENNReal.ofReal (38 * Cnear * t * L ^ 4) := by
    have hc := zero_le_one.trans hCnear
    have hb := ENNReal.toReal_nonneg (a := B)
    have he := ENNReal.toReal_nonneg (a := E)
    have hpow : 0 ≤ 1 + B.toReal + E.toReal := by positivity
    rw [← ENNReal.ofReal_toReal hb₀, ← ENNReal.ofReal_toReal he₀, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hb, ← ENNReal.ofReal_add (by positivity) he,
      ← ENNReal.ofReal_add hb he, ← ENNReal.ofReal_pow hpow,
      ← ENNReal.ofReal_mul (mul_nonneg hc (by positivity)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc (add_nonneg hθ₀ hϑ₀))] at hNr
    refine hNr.trans (ENNReal.ofReal_le_ofReal (countA_near_algebra hc ht.le ht' hL hb he
      hθ hbL heL (hϑt.trans (le_mul_of_one_le_right ht.le hL))))
  have hDil := hdil hν σbar T V hT z (c₀ := c₀) hi hσi ω
  have hCf₀ : 0 ≤ (Cfar : ℝ) := zero_le_one.trans hCf
  have hε₀ : 0 ≤ ε₀ := (by positivity : 0 ≤ 76 * (Cfar : ℝ) * Cnear * t).trans hε
  have hfour : (3 : ℝ) ^ (-(1 / 32 : ℝ) * ((i : ℝ) - V.scale)) * L ^ 4 = 1 :=
    countA_band_fourth_power _
  apply (ENNReal.ofReal_le_ofReal_iff hε₀).1
  refine hDil.trans ((mul_le_mul_right (add_le_add hF (mul_le_mul_right hnear' _)) _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCf₀]
  apply ENNReal.ofReal_le_ofReal
  have hdamp : (3 : ℝ) ^ (-(1 / 32 : ℝ) * ((i : ℝ) - V.scale)) *
      (38 * Cnear * t * L ^ 4) = 38 * Cnear * t := by
    linear_combination (38 * Cnear * t) * hfour
  rw [hdamp, mul_add]
  have hcancel : (Cfar : ℝ) * (ε₀ / (2 * (Cfar : ℝ))) = ε₀ / 2 := by
    field_simp [show (Cfar : ℝ) ≠ 0 from (zero_lt_one.trans_le hCf).ne']
  rw [hcancel]
  linarith only [hε]

end AnomalousScaling.Root
