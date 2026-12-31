module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import all SpontaneousStochasticity.LocalBlock.FinePairNorm

import SpontaneousStochasticity.Blocksetup.ForcingHolder

/-! # The rescaled Hölder load on the parent of a good cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_parent_oldLoad_weight {m h ℓ : ℤ} {β gamma σ sigmaTop : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓh : 4 * ℓ ≤ h) (hβ : 0 ≤ β) (hβγ : β + gamma ≤ 1 / 4)
    (hσ : 0 < σ) (hsigmaTop : 0 < sigmaTop)
    (hc : sigmaTop ≤ 5 / 3 * (3 : ℝ) ^ (gamma * (h : ℝ)) * σ) :
    σ⁻¹ * (3 : ℝ) ^ ((1 - β) * ((m + ℓ : ℤ) : ℝ)) ≤
      (5 / 3 * (3 : ℝ) ^ (-(h : ℝ) / 2)) *
        (sigmaTop⁻¹ * (3 : ℝ) ^ ((1 - β) * ((m + h : ℤ) : ℝ))) := by
  let L := (3 : ℝ) ^ ((1 - β) * ((m + ℓ : ℤ) : ℝ))
  let T := (3 : ℝ) ^ ((1 - β) * ((m + h : ℤ) : ℝ))
  let B := (3 : ℝ) ^ (gamma * (h : ℝ))
  let E := (3 : ℝ) ^ (-(h : ℝ) / 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hh : (0 : ℝ) ≤ h := by exact_mod_cast (show 0 ≤ h by omega)
  have hℓ₀ : (0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ₁ : 4 * (ℓ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hℓh
  have hBL : B * L ≤ E * T := by
    dsimp [B, L, E, T]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    push_cast
    have hc₁ := mul_le_mul_of_nonneg_right hβγ hh
    have hc₂ := mul_nonneg hβ hℓ₀
    linarith only [hc₁, hc₂, hℓ₁]
  have hprod := mul_le_mul_of_nonneg_right hc hL.le
  calc
    _ = sigmaTop⁻¹ * ((sigmaTop * L) * σ⁻¹) := by field_simp; ring
    _ ≤ sigmaTop⁻¹ * (((5 / 3 * B * σ) * L) * σ⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hσ.le))
        (inv_nonneg.mpr hsigmaTop.le)
    _ = sigmaTop⁻¹ * (5 / 3 * (B * L)) := by field_simp
    _ ≤ sigmaTop⁻¹ * (5 / 3 * (E * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBL (by norm_num))
        (inv_nonneg.mpr hsigmaTop.le)
    _ = _ := by dsimp [E, T]; ring

private theorem localBlock_forcingHolderGauge_mono_scale {d : ℕ} (a b : ℤ)
    (hab : a ≤ b) (σ : ℝ) (U : Set (Vec d)) (H : CoeffField d) :
    forcingHolderGauge a σ U H ≤ forcingHolderGauge b σ U H := by
  unfold forcingHolderGauge
  apply mul_le_mul_right
  apply add_le_add
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hab)) _
  · exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))) _

/-- On the parent window of scale `m + ℓ + 3`, the reduced load satisfies
the Hölder bound in `sections/05-contraction.tex:494–496`. Here `ℓ = n₂ - m`.
-/
theorem localBlock_goodLoadHolder (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m h ℓ : ℤ), 0 ≤ ℓ → 4 * ℓ ≤ h →
      ∀ (β gamma σ sigmaTop δ : ℝ), 0 ≤ β → β ≤ 1 / 4 → β + gamma ≤ 1 / 4 →
        0 < σ → 0 < sigmaTop → 0 ≤ δ →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      sigmaTop ≤ 5 / 3 * (3 : ℝ) ^ (gamma * (h : ℝ)) * σ →
      ∀ (z : Vec d) (V : Set (Vec d)),
      let n := m + ℓ
      let U := openCube z ((3 : ℝ) ^ (n + 3))
      U ⊆ V → ∀ H : Vec d → Mat d, ContDiffOn ℝ 2 H U →
      (∀ x ∈ U, (H x).transpose = -H x) →
      forcingHolderGauge (n + 3) σ U H ≤ ENNReal.ofReal δ →
      ∀ (w : Vec d → ℝ) (F : Vec d → Vec d),
        holderPairNorm (m + h) β sigmaTop V w F ≤ 1 →
        let G := fun x => (w x - volumeAverage U w) • blockColumnDivergence H x
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ (F + G)) ≤
          ENNReal.ofReal (C * (δ + (3 : ℝ) ^ (-(h : ℝ) / 2))) := by
  obtain ⟨C, hC, hprod⟩ := Blocksetup.forcingHolderStmt_cond d
  refine ⟨max (2 * C) (5 / 3), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro m h ℓ hℓ hℓh β gamma σ sigmaTop δ hβ hβ₁ hβγ hσ hsigmaTop hδ hscale hcomp z V n U
    hUV H hH hskew hG w F htop G
  let A (a : ℤ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (a : ℝ)))
  let B (a : ℤ) (s : ℝ) := ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (a : ℝ)))
  let S W := pairingHolderSeminormOn W (1 - β) w
  let T W (L : Vec d → Vec d) := pairingHolderSeminormOn W (1 - β) (HilbertVec.ofVec ∘ L)
  let E : ℝ := (3 : ℝ) ^ (-(h : ℝ) / 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : A n ≤ 2 * A (m + h) := by
    have he : (3 : ℝ) ^ (-β * (n : ℝ)) =
        (3 : ℝ) ^ (β * ((h - ℓ : ℤ) : ℝ)) * (3 : ℝ) ^ (-β * ((m + h : ℤ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      dsimp [n]
      push_cast
      ring
    have ha : (3 : ℝ) ^ (β * ((h - ℓ : ℤ) : ℝ)) ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_).trans hscale
      exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by omega)) hβ
    unfold A
    rw [he, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal ha) _
  change A (m + h) * S V + B (m + h) sigmaTop * T V F ≤ 1 at htop
  have h1 : A n * S U ≤ 2 := by
    refine (mul_le_mul' hA (localBlock_holderSeminorm_restrict hUV _ _)).trans ?_
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_right ((le_add_right le_rfl).trans htop) (2 : ℝ≥0∞)
  have hS : S U < ⊤ := by
    have ht := (h1.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
    rw [mul_comm] at ht
    exact ENNReal.lt_top_of_mul_ne_top_left ht (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hf : B n σ * T U F ≤ ENNReal.ofReal (5 / 3 * E) := by
    have hh := localBlock_parent_oldLoad_weight (m := m) hℓ hℓh hβ hβγ hσ hsigmaTop hcomp
    have hb : B n σ ≤ ENNReal.ofReal (5 / 3 * E) * B (m + h) sigmaTop := by
      unfold B
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hh
    refine (mul_le_mul' hb (localBlock_holderSeminorm_restrict hUV _ _)).trans ?_
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_right ((le_add_left le_rfl).trans htop) _
  have hG' := (localBlock_forcingHolderGauge_mono_scale n (n + 3) (by omega) σ U H).trans hG
  have hpert := hprod n (n + 3) (by omega) le_rfl z σ β hσ hβ hβ₁ H hH hskew w hS
  have hg : B n σ * T U G ≤ ENNReal.ofReal (2 * C * δ) := by
    have hsmall : B n σ * T U G ≤
        ENNReal.ofReal C * forcingHolderGauge n σ U H * (A n * S U) := by
      refine le_trans ?_ (hpert.trans_eq (by rw [mul_assoc]))
      unfold B
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul_right (le_add_right le_rfl) _
    refine hsmall.trans ((mul_le_mul' (mul_le_mul_right hG' _) h1).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    ac_rfl
  have ha : T U (F + G) ≤ T U F + T U G := by
    have he : (HilbertVec.ofVec ∘ (F + G)) = (HilbertVec.ofVec ∘ F) + (HilbertVec.ofVec ∘ G) := by
      funext x
      rfl
    unfold T
    rw [he]
    exact localBlock_holderSeminorm_add _ _ _ _
  change B n σ * T U (F + G) ≤ _
  refine (mul_le_mul_right ha _).trans ?_
  rw [mul_add]
  refine (add_le_add hf hg).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ max (2 * C) (5 / 3) * E + max (2 * C) (5 / 3) * δ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
