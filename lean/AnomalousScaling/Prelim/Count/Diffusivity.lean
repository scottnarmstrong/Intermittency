module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-!
# Diffusivity estimates for the bad-scale count

The shifted inverse bound and the comparator estimate in
AZ, `sections/05-preliminaries.tex:259,263`, follow from `e.pre.ratio` and ABK26 (3.3).
-/

public section

open Algsuperdiff.Section3

namespace AnomalousScaling.Prelim

theorem count_comparator_of_approx {l' l : ℤ} (hl : l' ≤ l)
    {γ ν cstar r a b : ℝ} (hγ : 0 < γ) (hγs : γ ≤ 1 / 512) (hcstar : 0 < cstar)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 3) (ha : 0 < a) (hb : 0 < b)
    (happroxA : |a - Real.sqrt (ν ^ 2 + cstar * γ⁻¹ *
      (3 : ℝ) ^ (2 * γ * ((l' - 2 : ℤ) : ℝ)))| ≤ r * a)
    (happroxB : |b - Real.sqrt (ν ^ 2 + cstar * γ⁻¹ *
      (3 : ℝ) ^ (2 * γ * (l : ℝ)))| ≤ r * b) :
    |b / a - 1| ≤ (3 : ℝ) ^ (((l : ℝ) - l') / 256) *
      (2 * (3 : ℝ) ^ (1 / 128 : ℝ) * (512 * γ + 2 * r)) := by
  let Δ : ℝ := (l : ℝ) - l'
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (by exact_mod_cast hl)
  let S (k : ℤ) := Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (k : ℝ)))
  let A := (3 : ℝ) ^ (γ * (Δ + 2))
  let F := (3 : ℝ) ^ (Δ / 256)
  let K := (3 : ℝ) ^ (1 / 128 : ℝ)
  have hA₁ : 1 ≤ A := Real.one_le_rpow (by norm_num) (by dsimp [Δ] at hΔ ⊢; positivity)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA₁
  have hF : 0 < F := Real.rpow_pos_of_pos three_pos _
  have hK : 0 < K := Real.rpow_pos_of_pos three_pos _
  have hS : S (l' - 2) ≤ S l := by
    unfold S
    apply Real.sqrt_le_sqrt
    have hlr : ((l' - 2 : ℤ) : ℝ) ≤ l := by exact_mod_cast (show l' - 2 ≤ l by lia)
    have he := mul_le_mul_of_nonneg_left hlr (show 0 ≤ 2 * γ by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he)
      (show 0 ≤ cstar * γ⁻¹ by positivity)) _
  have hSA : S l ≤ A * S (l' - 2) := by
    have heq : (3 : ℝ) ^ (2 * γ * (l : ℝ)) =
        A ^ 2 * (3 : ℝ) ^ (2 * γ * ((l' - 2 : ℤ) : ℝ)) := by
      dsimp only [A, Δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    rw [← Real.sqrt_sq hA₀, ← Real.sqrt_mul (sq_nonneg A)]
    apply Real.sqrt_le_sqrt
    rw [heq, mul_add, mul_left_comm (A ^ 2) (cstar * γ⁻¹), ← mul_assoc (cstar * γ⁻¹)]
    rw [mul_assoc (cstar * γ⁻¹)]
    exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg ν) (one_le_pow₀ hA₁)) _
  have hA : A ≤ F * K := by
    dsimp only [A, F, K]
    rw [← Real.rpow_add three_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hγs) (show 0 ≤ Δ + 2 by positivity), hΔ]
  have hdiff : A - 1 ≤ 512 * γ * (F * K) := by
    let x := γ * (Δ + 2) * Real.log 3
    let y := (Δ + 2) / 512 * Real.log 3
    have hx : Real.exp x = A := by dsimp only [A, x]; rw [Real.rpow_def_of_pos three_pos]; congr 1; ring
    have hy : Real.exp y = (3 : ℝ) ^ ((Δ + 2) / 512) := by
      rw [Real.rpow_def_of_pos three_pos]; congr 1; dsimp [y]; ring
    have hn := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at hn
    have hsub : A - 1 ≤ x * A := by rw [hx] at hn; linarith only [hn]
    have hxy : x = 512 * γ * y := by dsimp [x, y]; ring
    have hyexp : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
    have hprod : Real.exp y * A ≤ F * K := by
      rw [hy, show A = (3 : ℝ) ^ (γ * (Δ + 2)) from rfl, ← Real.rpow_add three_pos]
      dsimp only [F, K]
      rw [← Real.rpow_add three_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hγs) (show 0 ≤ Δ + 2 by positivity)]
    rw [hxy, mul_assoc] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hyexp hA₀).trans hprod) (by positivity))
  change |a - S (l' - 2)| ≤ r * a at happroxA
  change |b - S l| ≤ r * b at happroxB
  have haL : (1 - r) * a ≤ S (l' - 2) := by linarith only [(abs_le.mp happroxA).2]
  have haU : S (l' - 2) ≤ (1 + r) * a := by linarith only [(abs_le.mp happroxA).1]
  have hbL : (1 - r) * b ≤ S l := by linarith only [(abs_le.mp happroxB).2]
  have hbU : S l ≤ (1 + r) * b := by linarith only [(abs_le.mp happroxB).1]
  have hu : (1 - r) * (b / a) ≤ A * (1 + r) := by
    rw [← mul_div_assoc, div_le_iff₀ ha, mul_assoc]
    exact hbL.trans (hSA.trans (mul_le_mul_of_nonneg_left haU hA₀))
  have hd : 1 - r ≤ (1 + r) * (b / a) := by
    rw [← mul_div_assoc, le_div_iff₀ ha]
    exact haL.trans (hS.trans hbU)
  have hB : 0 ≤ F * K := mul_nonneg hF.le hK.le
  have hC : A - 1 + 2 * A * r ≤ (F * K) * (512 * γ + 2 * r) := by
    calc
      _ ≤ 512 * γ * (F * K) + 2 * (F * K) * r :=
        add_le_add hdiff (by gcongr)
      _ = _ := by ring
  have hB₁ : 1 ≤ F * K := hA₁.trans hA
  have hD₀ : 0 ≤ 512 * γ + 2 * r := by positivity
  rw [abs_le]
  constructor
  · have hbdiv := div_nonneg hb.le ha.le
    have hlow : -(2 * r) ≤ b / a - 1 := by
      by_cases hratio : 1 ≤ b / a
      · linarith only [hratio, hr]
      · nlinarith only [hd, mul_nonneg hr (sub_nonneg.mpr (le_of_not_ge hratio))]
    have hbound := le_mul_of_one_le_left hD₀ hB₁
    nlinarith only [hlow, hbound, hγ, hD₀,
      show F * (2 * K * (512 * γ + 2 * r)) = 2 * ((F * K) * (512 * γ + 2 * r)) by ring]
  · have hr₂ : (1 / 2 : ℝ) ≤ 1 - r := by linarith only [hr']
    have huv : (1 - r) * (b / a - 1) ≤ (F * K) * (512 * γ + 2 * r) := by
      have hh := mul_nonneg (sub_nonneg.mpr hA₁) hr
      nlinarith only [hu, hC, hh]
    by_cases hratio : 1 ≤ b / a
    · have h := mul_le_mul_of_nonneg_right hr₂ (sub_nonneg.mpr hratio)
      nlinarith only [h, huv,
        show F * (2 * K * (512 * γ + 2 * r)) = 2 * ((F * K) * (512 * γ + 2 * r)) by ring]
    · exact (sub_nonpos.mpr (le_of_not_ge hratio)).trans (by positivity)

/-- The shifted inverse bound and the two comparator estimates used in Step 2. -/
theorem pre_count_diffusivity (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 512 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ l' l : ℤ, l' ≤ l →
          (sigmaBar M (l' - 2))⁻¹ ≤ C * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (l' : ℝ))) ∧
          1 / 2 ≤ sigmaBar M l / sigmaBar M (l' - 2) ∧
          |sigmaBar M l / sigmaBar M (l' - 2) - 1| ≤
            C * (3 : ℝ) ^ (1 / 256 * ((l : ℝ) - l')) * (Real.sqrt γ * (1 + |Real.log γ|)) := by
  obtain ⟨Cd, hCd, hcomp⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨δ, hδ, hcmp⟩ := hcomp cstar hcstar
  let H := Cd * cstar⁻¹ ^ 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨τ, hτ, hsmall⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := H) (q := 1) (eps := 1 / 3) hH (by norm_num) (by norm_num)
  let G := Cd⁻¹ ^ 10 * cstar ^ 10
  have hG : 0 < G := by dsimp [G]; positivity
  let γ₀ := min (1 / 512) (min δ (min τ G))
  let K := (3 : ℝ) ^ (1 / 128 : ℝ)
  let C₁ := 3 * (3 / 2 * cstar ^ (-(1 / 2 : ℝ)))
  let C₂ := 2 * K * (512 + 2 * H)
  let C := max 1 (max C₁ C₂)
  refine ⟨C, γ₀, le_max_left .., lt_min (by norm_num) (lt_min hδ.1 (lt_min hτ hG)),
    min_le_left .., ?_⟩
  intro γ M hM hγ₀ l' l hl
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγs := hγ₀.trans (min_le_left (1 / 512 : ℝ) (min δ (min τ G)))
  have hrest := hγ₀.trans (min_le_right (1 / 512 : ℝ) (min δ (min τ G)))
  have hδ' := hrest.trans (min_le_left δ (min τ G))
  have hτ' := (hrest.trans (min_le_right δ (min τ G))).trans (min_le_left τ G)
  have hG' := (hrest.trans (min_le_right δ (min τ G))).trans (min_le_right τ G)
  have happ := (hcmp γ M hM).1 hG'
  have hratio := (hcmp γ M hM).2 hδ'
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hR := hratio (l' - 2) l (by lia)
  have hI := (hratio (l' - 2) (l' - 2) le_rfl).2.2
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, (le_div_iff₀ (hσ _)).2 hR.1, ?_⟩
  · change (sigmaBar M (l' - 2))⁻¹ * (3 : ℝ) ^ (γ * ((l' - 2 : ℤ) : ℝ)) ≤ _ at hI
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos three_pos _)] at hI
    rw [div_eq_mul_inv, ← Real.rpow_neg three_pos.le, Int.cast_sub, Int.cast_ofNat] at hI
    have hp : (3 : ℝ) ^ (-(γ * ((l' : ℝ) - 2))) =
        (3 : ℝ) ^ (2 * γ) * (3 : ℝ) ^ (-(γ * (l' : ℝ))) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    rw [hp] at hI
    have h3 : (3 : ℝ) ^ (2 * γ) ≤ 3 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (show 2 * γ ≤ 1 by linarith only [hγs])).trans_eq (Real.rpow_one 3)
    refine hI.trans ?_
    calc
      _ ≤ (3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) *
          (3 * (3 : ℝ) ^ (-(γ * (l' : ℝ)))) := by gcongr
      _ = C₁ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (l' : ℝ))) := by dsimp [C₁]; ring
      _ ≤ _ := by gcongr
  · let r := H * Real.sqrt γ * |Real.log γ|
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr' : r ≤ 1 / 3 := by
      have h := hsmall γ hγ hτ'
      change H * (Real.sqrt γ * (|Real.log γ| ^ (1 : ℝ))) ≤ 1 / 3 at h
      rwa [Real.rpow_one, ← mul_assoc] at h
    have h := count_comparator_of_approx hl hγ hγs hcstar hr hr' (hσ _) (hσ _)
      (happ (l' - 2)) (happ l)
    have hγsqrt : γ ≤ Real.sqrt γ := by
      have hs := Real.sq_sqrt hγ.le
      nlinarith only [hs, hγs, Real.sqrt_nonneg γ]
    have hB : 512 * γ + 2 * r ≤ (512 + 2 * H) * (Real.sqrt γ * (1 + |Real.log γ|)) := by
      dsimp only [r]
      have h := mul_le_mul_of_nonneg_left hγsqrt (by norm_num : (0 : ℝ) ≤ 512)
      nlinarith only [h, Real.sqrt_nonneg γ, hH, abs_nonneg (Real.log γ),
        mul_nonneg (show 0 ≤ Real.sqrt γ by positivity) (abs_nonneg (Real.log γ)),
        mul_nonneg hH (Real.sqrt_nonneg γ)]
    refine h.trans ?_
    rw [show ((l : ℝ) - l') / 256 = 1 / 256 * ((l : ℝ) - l') by ring]
    calc
      _ ≤ (3 : ℝ) ^ (1 / 256 * ((l : ℝ) - l')) *
          (2 * K * ((512 + 2 * H) * (Real.sqrt γ * (1 + |Real.log γ|)))) := by gcongr
      _ = C₂ * (3 : ℝ) ^ (1 / 256 * ((l : ℝ) - l')) *
          (Real.sqrt γ * (1 + |Real.log γ|)) := by dsimp [C₂]; ring
      _ ≤ _ := by gcongr

end AnomalousScaling.Prelim
