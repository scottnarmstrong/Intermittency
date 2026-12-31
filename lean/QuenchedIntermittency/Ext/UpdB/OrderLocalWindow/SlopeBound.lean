module

public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeMean
public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.OrderTwo
import AnomalousScaling.Frozen.inner_smallest_scale
import IntermittentField.Corollaries.LLN.Facts

/-! # The slope on the localization cells

Section 11, Step 8.4, `(e.ord7.slope)` (`12-order.tex:500-507`): the mean over the localization points of the
slope sums is at most `C √γ`. For the scales down to `J₀` below the cells, the molecular ratio is at most
`1 / h` and the growth theorem at order two applies; below them the floor at order two and the weight `3^{-n}`
suffice. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

/-- The weight `3^{-n}` absorbs the two bounds for the deviations. -/
private theorem weighted_term_le {A B e γ : ℝ} {n : ℕ} {J₀ : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJ : (3 : ℝ) ^ (-((J₀ : ℝ) / 2)) ≤ Real.sqrt γ)
    (h₁ : (n : ℤ) ≤ J₀ → e ≤ A * Real.sqrt γ)
    (h₂ : J₀ < (n : ℤ) → e ≤ B * (3 : ℝ) ^ ((n : ℝ) / 4)) :
    (3 : ℝ) ^ (-(n : ℤ)) * e ≤ (A + B) * Real.sqrt γ * ((3 : ℝ) ^ (-(1 / 4) : ℝ)) ^ n := by
  have hs := Real.sqrt_nonneg γ
  have hw : (3 : ℝ) ^ (-(n : ℤ)) = (3 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  have hr : ((3 : ℝ) ^ (-(1 / 4) : ℝ)) ^ n = (3 : ℝ) ^ (-((n : ℝ) / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
    congr 1
    ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hw, hr]
  have hp : (0 : ℝ) < (3 : ℝ) ^ (-((n : ℝ) / 4)) := Real.rpow_pos_of_pos three_pos _
  rcases le_or_gt (n : ℤ) J₀ with h | h
  · have h3 : (3 : ℝ) ^ (-(n : ℝ)) ≤ (3 : ℝ) ^ (-((n : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hn])
    calc _ ≤ (3 : ℝ) ^ (-(n : ℝ)) * (A * Real.sqrt γ) :=
          mul_le_mul_of_nonneg_left (h₁ h) (by positivity)
      _ ≤ (3 : ℝ) ^ (-((n : ℝ) / 4)) * ((A + B) * Real.sqrt γ) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_right (by linarith only [hB]) hs) (by positivity) hp.le
      _ = _ := mul_comm _ _
  · have h3 : (3 : ℝ) ^ (-((n : ℝ) / 2)) ≤ Real.sqrt γ := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hJ
      have : (J₀ : ℝ) ≤ n := by exact_mod_cast h.le
      linarith only [this]
    calc _ ≤ (3 : ℝ) ^ (-(n : ℝ)) * (B * (3 : ℝ) ^ ((n : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (h₂ h) (by positivity)
      _ = B * (3 : ℝ) ^ (-((n : ℝ) / 2)) * (3 : ℝ) ^ (-((n : ℝ) / 4)) := by
          rw [mul_left_comm, mul_assoc, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
          congr 2
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hp.le
          exact (mul_le_mul_of_nonneg_left h3 hB).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hA]) hs)

/-- **The slope on the localization cells**, `(e.ord7.slope)`. -/
theorem exists_slope_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {Cf K : ℝ} (hCf : 1 ≤ Cf) (hK : 0 ≤ K) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ l s J₀ : ℤ, 0 ≤ J₀ → s ≤ l - 5 →
      40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - s).toNat →
      Real.sqrt γ * (((l + 2 - s + J₀ : ℤ) : ℝ)) ≤ K →
      (3 : ℝ) ^ (-((J₀ : ℝ) / 2)) ≤ Real.sqrt γ →
      molecularRatio M.nu γ cstar (s - J₀ + 2) ≤ 1 / blockLength κ γ →
      ∀ ζ : Vec d, vecNorm ζ = 1 →
      (∀ (k : ℤ) (hk : k + 2 ≤ l + 2), structureFn M ζ 2 (l + 2) k hk ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ (Cf * Real.sqrt γ * ((l + 2 - k : ℤ) : ℝ)))) →
      ∀ (uJ : Fin d → ℤ) [Fintype (qiwinlowA_points l s 0 uJ)],
        (∫⁻ ω, (∑ z : qiwinlowA_points l s 0 uJ, slopeSum M (l + 2) s ζ z.1 ω) /
          (Fintype.card (qiwinlowA_points l s 0 uJ) : ℝ≥0∞) ∂M.P.toMeasure) ≤
            ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H₁⟩ := structureFn_two_le d hd cstar hcstar κ hκ
  obtain ⟨γ₂, C₂, hγ₂, -, hC₂, H₂⟩ := (inner_smallest_scale d hd cstar hcstar).2
  have hρ := qiwinlowA_density_pos d
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hCf0 : 0 < Cf := zero_lt_one.trans_le hCf
  let D := C₁ * (1 + K)
  have hD : 0 < D := by positivity
  let A := 2 * D + 2 * C₂
  let B := 2 * (Cf * (3 : ℝ) ^ (Cf * K))
  let r : ℝ := (3 : ℝ) ^ (-(1 / 4) : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos three_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr1' : 0 < 1 - r := sub_pos.2 hr1
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let T := min (1 / D) (min (1 / (4 * Cf)) (1 / C₂))
  have hT : 0 < T := by positivity
  refine ⟨5 / 4 * (qiwinlowA_density d)⁻¹ * ((A + B) * (1 - r)⁻¹), min γ₁ (min γ₂ (T ^ 2)),
    by positivity, lt_min hγ₁ (lt_min hγ₂ (by positivity)), ?_⟩
  intro γ hγ hle M hM hR l s J₀ hJ₀ hs hbig hrange hJ hmol ζ hζ hfloor uJ _
  simp only [le_min_iff] at hle
  have hsq := Real.sqrt_nonneg γ
  have hsT : Real.sqrt γ ≤ T := (Real.sqrt_le_sqrt hle.2.2).trans_eq (Real.sqrt_sq hT.le)
  have hs1 : D * Real.sqrt γ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).1 (hsT.trans (min_le_left _ _))
  have hs2 : Cf * Real.sqrt γ ≤ 1 / 4 := by
    have := (le_div_iff₀ (show 0 < 4 * Cf by positivity)).1
      (hsT.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [this]
  have hs3 : C₂ * Real.sqrt γ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC₂0).1 (hsT.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hβ : |betaAt M (l + 2)| ≤ C₂ * Real.sqrt γ := ((H₂ γ hγ hle.2.1 M hM hR).1).1 _
  have hmean : meanFactor M (l + 2) = 1 + betaAt M (l + 2) := rfl
  have hβ' := abs_le.1 hβ
  -- the expected deviation at the depth `n`
  have hterm (n : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) *
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (s - n) l) fun y ↦
        cellDeviation M (l + 2) (s - n) ζ ω y) ∂M.P.toMeasure) ≤
      ENNReal.ofReal ((A + B) * Real.sqrt γ * r ^ n) := by
    have hk : s - n + 2 ≤ l + 2 := by omega
    have hdev {X : ℝ} (hX : 0 ≤ X) (h : structureFn M ζ 2 (l + 2) (s - n) hk ≤ ENNReal.ofReal X) :
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (s - n) l) fun y ↦
          cellDeviation M (l + 2) (s - n) ζ ω y) ∂M.P.toMeasure) ≤
          ENNReal.ofReal (X - 2 * meanFactor M (l + 2) + 1) := by
      have h := lintegral_deviation_le hd hcstar M hM hR hk hζ hX h
      rw [show l + 2 - 2 = l by omega] at h
      exact h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hls : (0 : ℝ) ≤ ((l + 2 - s : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ l + 2 - s by omega)
    have hJ₀' : (0 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
    rcases le_or_gt (n : ℤ) J₀ with h | h
    · have hgrow := H₁ γ hγ hle.1 M hM hR (s - n) (l + 2) hk
        ((Corollaries.LLN.molecularRatio_anti hγ hcstar.1 (by omega)).trans hmol) ζ hζ
      have hx : C₁ * Real.sqrt γ + C₁ * (γ * (((l + 2 : ℤ) : ℝ) - ((s - n : ℤ) : ℝ))) ≤ D * Real.sqrt γ := by
        have h1 : Real.sqrt γ * (((l + 2 : ℤ) : ℝ) - ((s - n : ℤ) : ℝ)) ≤ K := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hsq) hrange
          have : (n : ℝ) ≤ J₀ := by exact_mod_cast h
          push_cast
          linarith only [this]
        have h2 : γ * (((l + 2 : ℤ) : ℝ) - ((s - n : ℤ) : ℝ)) ≤ Real.sqrt γ * K := by
          conv_lhs => rw [← Real.mul_self_sqrt hγ.le]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hsq
        have h3 := mul_le_mul_of_nonneg_left h2 hC₁0.le
        calc _ ≤ C₁ * Real.sqrt γ + C₁ * (Real.sqrt γ * K) := by linarith only [h3]
          _ = _ := by simp only [D]; ring
      have hexp : Real.exp (C₁ * Real.sqrt γ + C₁ * (γ * (((l + 2 : ℤ) : ℝ) - ((s - n : ℤ) : ℝ)))) ≤
          1 + 2 * (D * Real.sqrt γ) := by
        refine (Real.exp_le_exp.2 hx).trans ?_
        have h0 : 0 ≤ D * Real.sqrt γ := by positivity
        have h1 := Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith only [h0], hs1⟩)
        have h2 := (abs_le.1 h1).2
        have h3 : (D * Real.sqrt γ) ^ 2 ≤ D * Real.sqrt γ := by
          rw [sq]
          exact mul_le_of_le_one_left h0 hs1
        linarith only [h2, h3]
      have h1 := hdev (Real.exp_pos _).le hgrow
      refine (mul_le_mul' le_rfl h1).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (weighted_term_le hA.le hB.le hJ (fun _ ↦ ?_)
        fun h' ↦ (not_lt.2 h h').elim)
      rw [hmean]
      simp only [A]
      linarith only [hexp, hβ'.1]
    · have hfl := hfloor (s - n) hk
      have h1 := hdev (by positivity) hfl
      refine (mul_le_mul' le_rfl h1).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (weighted_term_le hA.le hB.le hJ
        (fun h' ↦ (not_lt.2 h' h).elim) fun _ ↦ ?_)
      have hexp : Cf * Real.sqrt γ * ((l + 2 - (s - n) : ℤ) : ℝ) ≤ Cf * K + (n : ℝ) / 4 := by
        have h2 : Real.sqrt γ * ((l + 2 - s : ℤ) : ℝ) ≤ K := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hsq) hrange
          push_cast
          linarith only [hJ₀']
        have h3 := mul_le_mul_of_nonneg_left h2 hCf0.le
        have h4 := mul_le_mul_of_nonneg_right hs2 hn
        push_cast at h3 ⊢
        linarith only [h3, h4]
      have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) hexp
      rw [Real.rpow_add three_pos] at hpow
      have h5 := mul_le_mul_of_nonneg_left hpow hCf0.le
      have h6 : 1 ≤ Cf * ((3 : ℝ) ^ (Cf * K) * (3 : ℝ) ^ ((n : ℝ) / 4)) :=
        one_le_mul_of_one_le_of_one_le hCf (one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow (by norm_num) (by positivity)))
      rw [hmean]
      simp only [B]
      linarith only [h5, h6, hβ'.1, hs3]
  refine (lintegral_average_slopeSum_le hd M hs hbig uJ ζ).trans ?_
  refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hterm)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hr0.le hr1, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end QuenchedIntermittency.OrderLocalWindow
