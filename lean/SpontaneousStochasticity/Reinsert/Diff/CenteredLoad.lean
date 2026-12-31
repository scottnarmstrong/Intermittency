module

public import SpontaneousStochasticity.Reinsert.Diff.QuarterLoad
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.BlockDuality.OpenCube
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderData
import Algsuperdiff.Section5.Support.HolderCalculus

/-! # The fractional norm of a centered scalar times a Lipschitz load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section5.Support Pairing Perturb BlockDuality
open scoped ENNReal

private theorem reinsertion_scalar_ambient_holder {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Vec d)} {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) {w : Vec d → ℝ}
    (hw : pairingHolderSeminormOn U α w < ⊤) :
    HolderSeminormBoundOn U α (d * (pairingHolderSeminormOn U α w).toReal) w := by
  intro x hx y hy
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : euclideanDist x y ≤ d * ‖x - y‖ := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  have hp := Real.rpow_le_rpow (euclideanDist_nonneg _ _) he hα
  rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)] at hp
  have hdim := (Real.rpow_le_rpow_of_exponent_le hd' hα₁).trans_eq (Real.rpow_one _)
  calc
    _ ≤ (pairingHolderSeminormOn U α w).toReal * euclideanDist x y ^ α :=
      perturb_pair_norm_le hw hx hy
    _ ≤ _ := by
      rw [mul_comm (d : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hp.trans (mul_le_mul_of_nonneg_right hdim (Real.rpow_nonneg (norm_nonneg _) _)))
        ENNReal.toReal_nonneg

/-- On the centered observation cube, the scale-correct (L^2+H^{1/4})
norm of the centered product is bounded by the potential's Hölder
seminorm times the supremum and Lipschitz bounds of the vector factor. -/
theorem reinsertion_quarter_centered_load (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (β : ℝ), 0 ≤ β → β ≤ 1 / 4 →
      let r := (3 : ℝ) ^ m
      let U := openCube (0 : Vec d) r
      let Q := originCube d m
      let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
      ∀ (w : Vec d → ℝ) (D : Vec d → Vec d) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      IntegrableOn w U →
      let P := pairingHolderSeminormOn U (1 - β) w
      P < ⊤ →
      (∀ x ∈ U, ‖D x‖ ≤ A) →
      (∀ x ∈ U, ∀ y ∈ U, ‖D x - D y‖ ≤ B * ‖x - y‖) →
      let F := fun x => (w x - volumeAverage U w) • D x
      MemCubeEuclideanFullWsp Q s FiniteLpExponent.two F ∧
        eLpNorm (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) +
          ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F ≤
          ENNReal.ofReal (C * (r * A + r ^ 2 * B) * r ^ (-β)) * P := by
  obtain ⟨C, hC, HC⟩ := reinsertion_quarter_load_of_holder d hd
  refine ⟨2 * C * d, by positivity, ?_⟩
  intro m β hβ hβ₁ r U Q s w D A B hA hB hw P hP hD hLip F
  let α := 1 - β
  let L : ℝ := d * P.toReal
  let S := L * r ^ α
  have hα : (3 / 4 : ℝ) ≤ α := by dsimp only [α]; linarith only [hβ₁]
  have hα₁ : α ≤ 1 := by dsimp only [α]; linarith only [hβ]
  have hpos : 0 < r := by positivity
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hS : 0 ≤ S := mul_nonneg hL (Real.rpow_nonneg hpos.le _)
  have he : U = openCubeSet Q := block_openCube_origin m
  have hdiam (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) : ‖x - y‖ ≤ r :=
    norm_sub_le_of_mem_openCubeSet_originCube (he ▸ hx) (he ▸ hy)
  have hhol := reinsertion_scalar_ambient_holder (by omega : 1 ≤ d)
    (by linarith only [hα] : 0 ≤ α) hα₁ hP
  have hvol : volume U = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side 0 hpos
  have hc (x : Vec d) (hx : x ∈ U) : ‖w x - volumeAverage U w‖ ≤ S := by
    rw [Real.norm_eq_abs]
    refine perturb_sub_average_le (he ▸ (measurableSet_openCubeSet Q)) ?_ ?_ hw ?_
    · rw [hvol]; exact ENNReal.ofReal_ne_top
    · rw [hvol, ENNReal.toReal_ofReal (pow_nonneg hpos.le _)]; exact pow_pos hpos _
    intro y hy
    rw [← Real.norm_eq_abs]
    exact (hhol x hx y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hdiam x hx y hy) (by linarith only [hα])) hL)
  have hws : HolderSeminormBoundOn U (3 / 4) (L * r ^ (α - 3 / 4))
      (fun x => w x - volumeAverage U w) := by
    apply holderSeminormBoundOn_lower_exponent _ hL (by norm_num) hα hdiam
    intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using hhol x hx y hy
  have hDs : HolderSeminormBoundOn U (3 / 4) (B * r ^ (1 / 4 : ℝ)) D := by
    have H : HolderSeminormBoundOn U 1 B D := by
      intro x hx y hy
      simpa only [Real.rpow_one] using hLip x hx y hy
    convert holderSeminormBoundOn_lower_exponent H hB (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num) hdiam using 2
    norm_num
  have hF := holderSeminormBoundOn_smul (by positivity) hS hws hc hDs hD
  have hf (x : Vec d) (hx : x ∈ U) : ‖F x‖ ≤ S * A := by
    rw [show F x = _ from rfl, norm_smul]
    exact mul_le_mul (hc x hx) (hD x hx) (norm_nonneg _) hS
  obtain ⟨hm, hn⟩ := HC m F (S * A) (L * r ^ (α - 3 / 4) * A + S * (B * r ^ (1 / 4 : ℝ)))
    (by positivity) (by positivity) (fun x hx => hf x (he.symm ▸ hx)) (he ▸ hF)
  rw [cubeScaleFactor_originCube] at hn
  refine ⟨hm, hn.trans ?_⟩
  have hpow : r ^ (3 / 4 : ℝ) * r ^ (α - 3 / 4) = r ^ α := by
    rw [← Real.rpow_add hpos, add_sub_cancel]
  have hpow' : r ^ (3 / 4 : ℝ) * r ^ (1 / 4 : ℝ) = r := by
    rw [← Real.rpow_add hpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hS' : S = (d : ℝ) * P.toReal * (r * r ^ (-β)) := by
    dsimp only [S, L, α]
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]
  rw [← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * (S * A + (S * A + S * (r * B))) := by
      congr 1
      unfold S
      linear_combination A * L * hpow + L * r ^ α * B * hpow'
    _ ≤ C * (2 * (S * A + S * (r * B))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith only [mul_nonneg hS (mul_nonneg hpos.le hB)]
    _ = _ := by rw [hS']; ring

end SpontaneousStochasticity.Reinsert
