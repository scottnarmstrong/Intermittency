module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import SpontaneousStochasticity.Blocksetup.ForcingHolder

/-! # Restricting the top solution and load to a fine pairing window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization MeasureTheory Pairing
open Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_holderSeminorm_restrict {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {U V : Set (Vec d)} (hUV : U ⊆ V) (α : ℝ)
    (f : Vec d → E) :
    pairingHolderSeminormOn U α f ≤ pairingHolderSeminormOn V α f := by
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (hUV hx)
    (le_iSup_of_le y (le_iSup_of_le (hUV hy) le_rfl)))

private theorem localBlock_holderSeminorm_add {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (U : Set (Vec d)) (α : ℝ) (f g : Vec d → E) :
    pairingHolderSeminormOn U α (f + g) ≤
      pairingHolderSeminormOn U α f + pairingHolderSeminormOn U α g := by
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ?_
  let t := euclideanDist x y ^ α
  have ht : 0 ≤ t := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  have hs : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
    simp only [Pi.add_apply, add_sub_add_comm]
  rw [hs]
  calc
    _ ≤ ENNReal.ofReal ((‖f x - f y‖ + ‖g x - g y‖) / t) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (norm_add_le _ _) ht)
    _ = ENNReal.ofReal (‖f x - f y‖ / t) + ENNReal.ofReal (‖g x - g y‖ / t) := by
      rw [add_div, ENNReal.ofReal_add (div_nonneg (norm_nonneg _) ht) (div_nonneg (norm_nonneg _) ht)]
    _ ≤ _ := by
      have hterm (a : Vec d → E) : ENNReal.ofReal (‖a x - a y‖ / t) ≤
          ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y, ENNReal.ofReal (‖a x - a y‖ / euclideanDist x y ^ α) :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
          (le_iSup_of_le hxy le_rfl))))
      exact add_le_add (hterm f) (hterm g)

private theorem localBlock_normalizedLoadWeight_le {m h : ℤ} {β gamma σ sigmaTop : ℝ}
    (hh : 0 ≤ h) (hβγ : β + gamma ≤ 1) (hσ : 0 < σ) (hsigmaTop : 0 < sigmaTop)
    (hcomp : sigmaTop ≤ 5 / 3 * (3 : ℝ) ^ (gamma * (h : ℝ)) * σ) :
    σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) ≤
      2 * (sigmaTop⁻¹ * (3 : ℝ) ^ ((1 - β) * ((m + h : ℤ) : ℝ))) := by
  let L := (3 : ℝ) ^ ((1 - β) * (m : ℝ))
  let T := (3 : ℝ) ^ ((1 - β) * ((m + h : ℤ) : ℝ))
  let B := (3 : ℝ) ^ (gamma * (h : ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hBL : B * L ≤ T := by
    dsimp [B, L, T]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    push_cast
    have hc : gamma * (h : ℝ) ≤ (1 - β) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hβγ]) (by exact_mod_cast hh)
    linarith only [hc]
  have h := mul_le_mul_of_nonneg_right hcomp hL.le
  calc
    _ = sigmaTop⁻¹ * ((sigmaTop * L) * σ⁻¹) := by field_simp; ring
    _ ≤ sigmaTop⁻¹ * (((5 / 3 * B * σ) * L) * σ⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = sigmaTop⁻¹ * (5 / 3 * (B * L)) := by field_simp
    _ ≤ sigmaTop⁻¹ * (2 * T) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hBL (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (5 / 3 : ℝ) ≤ 2) hT.le))
      (inv_nonneg.mpr hsigmaTop.le)
    _ = _ := by dsimp [T]; ring

/-- The top pairing norm bounds the fine pairing norm after the upper
shells are moved to the load. The bound is simultaneous over all admissible
top solutions and loads, as used in `sections/05-contraction.tex:454–458`. -/
theorem localBlock_finePairNorm (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m h : ℤ), 0 ≤ h →
      ∀ (β gamma σ sigmaTop : ℝ), 0 ≤ β → β ≤ 1 / 4 → β + gamma ≤ 1 → 0 < σ → 0 < sigmaTop →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      sigmaTop ≤ 5 / 3 * (3 : ℝ) ^ (gamma * (h : ℝ)) * σ →
      ∀ (z : Vec d) (V : Set (Vec d)),
      let U := openCube z ((3 : ℝ) ^ (m + 1))
      U ⊆ V → ∀ H : Vec d → Mat d, ContDiffOn ℝ 2 H U →
      (∀ x ∈ U, (H x).transpose = -H x) →
      ∀ (w : Vec d → ℝ) (F : Vec d → Vec d),
        holderPairNorm (m + h) β sigmaTop V w F ≤ 1 →
        let G := fun x => (w x - volumeAverage U w) • blockColumnDivergence H x
        holderPairNorm m β σ U w (F + G) ≤
          3 + ENNReal.ofReal C * forcingHolderGauge m σ U H := by
  obtain ⟨C, hC, hprod⟩ := Blocksetup.forcingHolderStmt_cond d
  refine ⟨2 * C, by positivity, ?_⟩
  intro m h hh β gamma σ sigmaTop hβ hβ₁ hβγ hσ hsigmaTop hscale hcomp z V U hUV H hH hskew w F htop G
  let A (r : ℤ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (r : ℝ)))
  let B (r : ℤ) (s : ℝ) := ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (r : ℝ)))
  let S A := pairingHolderSeminormOn A (1 - β) w
  let T A (F : Vec d → Vec d) := pairingHolderSeminormOn A (1 - β) (HilbertVec.ofVec ∘ F)
  have hAV : A m ≤ 2 * A (m + h) := by
    have he : (3 : ℝ) ^ (-β * (m : ℝ)) =
        (3 : ℝ) ^ (β * (h : ℝ)) * (3 : ℝ) ^ (-β * ((m + h : ℤ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      push_cast
      ring
    unfold A
    rw [he, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hscale) _
  have hBV : B m σ ≤ 2 * B (m + h) sigmaTop := by
    unfold B
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (localBlock_normalizedLoadWeight_le hh hβγ hσ hsigmaTop hcomp)
  have hSU : S U ≤ S V := localBlock_holderSeminorm_restrict hUV _ _
  have hTU : T U F ≤ T V F := localBlock_holderSeminorm_restrict hUV _ _
  change A (m + h) * S V + B (m + h) sigmaTop * T V F ≤ 1 at htop
  have hpair : A m * S U + B m σ * T U F ≤ 2 := by
    calc
      _ ≤ (2 * A (m + h)) * S V + (2 * B (m + h) sigmaTop) * T V F :=
        add_le_add (mul_le_mul' hAV hSU) (mul_le_mul' hBV hTU)
      _ = 2 * (A (m + h) * S V + B (m + h) sigmaTop * T V F) := by rw [mul_add, mul_assoc, mul_assoc]
      _ ≤ 2 := by simpa only [mul_one] using mul_le_mul_right htop (2 : ℝ≥0∞)
  have hS : A m * S U ≤ 2 := (le_add_right le_rfl).trans hpair
  have hSf : S U < ⊤ := by
    have hfin : A m * S U < ⊤ := hS.trans_lt (by norm_num)
    have hpos : A m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    rw [mul_comm] at hfin
    exact ENNReal.lt_top_of_mul_ne_top_left hfin.ne hpos
  have hload := hprod m (m + 1) (by omega) (by omega) z σ β hσ hβ hβ₁ H hH hskew w hSf
  have hG : B m σ * T U G ≤
      ENNReal.ofReal C * forcingHolderGauge m σ U H * (A m * S U) := by
    refine le_trans ?_ (hload.trans_eq (by rw [mul_assoc]))
    unfold B
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right (le_add_right le_rfl) _
  have hadd : T U (F + G) ≤ T U F + T U G := by
    have he : (HilbertVec.ofVec ∘ (F + G)) = (HilbertVec.ofVec ∘ F) + (HilbertVec.ofVec ∘ G) := by
      funext x
      rfl
    unfold T
    rw [he]
    exact localBlock_holderSeminorm_add _ _ _ _
  change A m * S U + B m σ * T U (F + G) ≤ _
  calc
    _ ≤ A m * S U + B m σ * (T U F + T U G) :=
      add_le_add_right (mul_le_mul_right hadd _) _
    _ = (A m * S U + B m σ * T U F) + B m σ * T U G := by rw [mul_add, ← add_assoc]
    _ ≤ 2 + ENNReal.ofReal C * forcingHolderGauge m σ U H * 2 :=
      add_le_add hpair (hG.trans (mul_le_mul_right hS _))
    _ ≤ _ := by
      have hc : ENNReal.ofReal (2 * C) = 2 * ENNReal.ofReal C := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      rw [hc]
      exact add_le_add (by norm_num) (le_of_eq (by ac_rfl))

end SpontaneousStochasticity.LocalBlock
