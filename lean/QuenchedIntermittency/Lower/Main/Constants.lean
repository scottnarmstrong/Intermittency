module

public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Lower.Cells.Scales
import AnomalousScaling.Common.Range.Arithmetic

/-! # Numerical choices for the interior lower bound

The excess tolerance, scale spacing, and small-disorder threshold in
`05-lower.tex:18,32,34,38,40` are chosen before the random data.
-/

public section

open AnomalousScaling

namespace QuenchedIntermittency

private theorem qilowC_exists_decay {C ε a : ℝ} (hC : 0 < C) (hε : 0 < ε) (ha : 0 < a) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b → C * (3 : ℝ) ^ (-a * (b : ℝ)) ≤ ε := by
  let r := (3 : ℝ) ^ (-a)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hr₁
  refine ⟨N, fun b hb ↦ (le_div_iff₀' hC).1 ?_⟩
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  exact (pow_le_pow_of_le_one hr₀ hr₁.le hb).trans hN.le

/-- Choose the tolerances of the excess and comparison tests in Steps 1 and 4.
The coefficient `D` of the comparison budget is `3^(5(1+d/2))`;
`A` is the oscillation-test constant `B/c₁` from line 38. -/
theorem qilowC_choose_tolerances {B Cc A D C εstar q : ℝ}
    (hB : 0 < B) (hCc : 0 < Cc) (hA : 0 < A) (hD : 0 < D) (hC : 0 < C)
    (hεstar : 0 < εstar) (hq : 0 < q) (kstar : ℕ) :
    ∃ ε₁ : ℝ, ε₁ ∈ Set.Ioc 0 (1 / 4) ∧ 16 * Cc * B * ε₁ ^ 2 ≤ 1 / 25 ∧
      D * ε₁ * Real.sqrt A ≤ q / 3 ∧
    ∃ b : ℕ, kstar ≤ b ∧ C * (3 : ℝ) ^ (-(1 / 4 : ℝ) * (b : ℝ)) ≤ ε₁ / 2 ∧
    ∃ ε₂ : ℝ, ε₂ ∈ Set.Ioc 0 (1 / 4) ∧ ε₂ ≤ εstar ∧
      C * (b : ℝ) * ε₂ ≤ 1 ∧ C * Real.exp 1 * ε₂ ≤ ε₁ / 2 ∧
      D * C * ε₂ ≤ q / 3 := by
  let f := (400 * Cc * B)⁻¹
  let g := q / (3 * (D * Real.sqrt A))
  let ε₁ := min (1 / 4) (min f g)
  have hA' := Real.sqrt_pos.2 hA
  have hf : 0 < f := by dsimp [f]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (lt_min hf hg)
  have hε₁4 : ε₁ ≤ 1 / 4 := min_le_left ..
  have hε₁f : ε₁ ≤ f := (min_le_right ..).trans (min_le_left ..)
  have hε₁g : ε₁ ≤ g := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨N, hN⟩ := qilowC_exists_decay hC (show 0 < ε₁ / 2 by positivity)
    (by norm_num : (0 : ℝ) < 1 / 4)
  let b := max kstar N
  refine ⟨ε₁, ⟨hε₁, hε₁4⟩, ?_, ?_, b, le_max_left .., hN b (le_max_right ..), ?_⟩
  · have hh := (le_inv_mul_iff₀' (show 0 < 400 * Cc * B by positivity)).1
      (show ε₁ ≤ (400 * Cc * B)⁻¹ * 1 from (mul_one f).symm ▸ hε₁f)
    have hs : ε₁ ^ 2 ≤ ε₁ := by nlinarith only [mul_nonneg hε₁.le (show 0 ≤ 1 - ε₁ by linarith)]
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 400 * Cc * B by positivity)
    linarith only [hm, hh]
  · have hh := (le_div_iff₀ (by positivity : 0 < 3 * (D * Real.sqrt A))).1 hε₁g
    linarith only [hh]
  let ε₂ := min (1 / 4) (min εstar (min (C * ((b : ℝ) + 1))⁻¹
    (min (ε₁ / (2 * (C * Real.exp 1))) (q / (3 * (D * C))))))
  have hε₂ : 0 < ε₂ := by
    exact lt_min (by norm_num) (lt_min hεstar (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε₂tail := (min_le_right (1 / 4 : ℝ) _ : ε₂ ≤ _).trans (min_le_right εstar _)
  refine ⟨ε₂, ⟨hε₂, min_le_left ..⟩, (min_le_right ..).trans (min_le_left ..), ?_, ?_, ?_⟩
  · have h := (le_inv_mul_iff₀' (by positivity : 0 < C * ((b : ℝ) + 1))).1
      (by simpa only [mul_one] using hε₂tail.trans (min_le_left ..) :
        ε₂ ≤ (C * ((b : ℝ) + 1))⁻¹ * 1)
    nlinarith only [h, mul_nonneg hC.le hε₂.le]
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * (C * Real.exp 1))).1
      (hε₂tail.trans ((min_le_right ..).trans (min_le_left ..)))
    linarith only [h]
  · have h := (le_div_iff₀ (by positivity : 0 < 3 * (D * C))).1
      (hε₂tail.trans ((min_le_right ..).trans (min_le_right ..)))
    linarith only [h]

/-- After choosing the error budget and the auxiliary length `b`, choose
the spacing `Δ` for the two exponentially decaying resampling errors. -/
theorem qilowC_choose_spacing {Creg C : ℝ} (hreg : 0 ≤ Creg) (hC : 0 < C)
    {q : ℝ} (hq : 0 < q) (b jd : ℕ) :
    ∃ Δ : ℕ, b + 10 ≤ Δ ∧ jd + 20 ≤ Δ ∧
      let j := Δ - jd - 2
      Creg * Real.exp (2 * Creg) * Real.exp (-(2 * ((j : ℝ) + 1))) ≤ 1 / 1000 ∧
      C * (3 : ℝ) ^ (-(7 / 8 : ℝ) * (j : ℝ)) ≤ q := by
  obtain ⟨J, hJ⟩ := exists_depth_threshold hreg
  obtain ⟨N, hN⟩ := qilowC_exists_decay hC hq (by norm_num : (0 : ℝ) < 7 / 8)
  let Δ := max (b + 10) (jd + 2 + max 18 (max J N))
  have hΔ : jd + 2 + max 18 (max J N) ≤ Δ := le_max_right ..
  have hM : 18 ≤ max 18 (max J N) := le_max_left ..
  have hMJ : J ≤ max 18 (max J N) := (le_max_left ..).trans (le_max_right ..)
  have hMN : N ≤ max 18 (max J N) := (le_max_right ..).trans (le_max_right ..)
  exact ⟨Δ, le_max_left .., by omega, hJ _ (by omega), hN _ (by omega)⟩

/-- The block-length conditions and the scalar small-disorder inequalities
of Steps 1, 3 and 4 hold uniformly below one threshold. Here `Γ` is the
minimum of the previously supplied thresholds, and `q₁`, `q₂` are the
budgets for the `γ^(1/4)` comparison error and `γ^(3/8)` skew size. -/
theorem qilowC_choose_disorder {κ cflat Γ Cα Ct Cb δcnt CX P q₁ q₂ H : ℝ}
    (hκ : 2 / 3 < κ) (hc : 0 < cflat) (hΓ : 0 < Γ) (hCα : 0 < Cα)
    (hCt : 0 < Ct) (hCb : 0 < Cb) (hδ : 0 < δcnt) (hCX : 0 < CX)
    (hP : 0 < P) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) {Δ : ℕ} (hΔ : 0 < Δ) :
    ∃ γstar : ℝ, 0 < γstar ∧ γstar ≤ Γ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      H ≤ h ∧ 5 ≤ h ∧ 2 ≤ cflat * (γ * h) ^ (-(1 / 2 : ℝ)) ∧
      24 * (Δ : ℝ) * Cα * Real.sqrt γ ≤ 1 ∧
      Ct * γ ≤ 1 / (20 * (Δ : ℝ)) ∧ Cb * γ ≤ δcnt ∧
      P * Real.exp (-(|Real.log γ| / (8 * CX)) / (Cb * γ)) ≤ 1 / 1000 ∧
      γ ^ (1 / 4 : ℝ) ≤ q₁ ∧ γ ^ (3 / 8 : ℝ) ≤ q₂ := by
  obtain ⟨γh, hγh, hγhmax, Hh⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ
    (max H 5) (show (0 : ℝ) < 1 by norm_num) 1 (sq_pos_of_pos (half_pos hc))
  let D := 24 * (Δ : ℝ) * Cα
  let E := 8 * CX * Cb * (1000 * P + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  let γstar := min Γ (min γh (min (D⁻¹ ^ 2) (min ((20 * (Δ : ℝ) * Ct)⁻¹)
    (min (δcnt / Cb) (min (Real.log 2 / E) (min (q₁ ^ (4 : ℕ)) (q₂ ^ (8 / 3 : ℝ))))))))
  have hγstar : 0 < γstar := by
    have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    exact lt_min hΓ (lt_min hγh (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  refine ⟨γstar, hγstar, min_le_left .., ?_⟩
  intro γ hγ hγmax h
  have hrest := hγmax.trans (min_le_right ..)
  have hγh' : γ ≤ γh := hrest.trans (min_le_left ..)
  have hd := (hrest.trans (min_le_right ..) : γ ≤ _)
  have ht := (hd.trans (min_le_right ..) : γ ≤ _)
  have hb := (ht.trans (min_le_right ..) : γ ≤ _)
  have he := (hb.trans (min_le_right ..) : γ ≤ _)
  have hp := (he.trans (min_le_right ..) : γ ≤ _)
  have hlen : 0 ≤ blockLength κ γ := Int.ceil_nonneg
    (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))
  have hnat : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hlen
  obtain ⟨hh, hprod⟩ := Hh γ hγ hγh' _ hnat
  rw [Real.rpow_one, Real.rpow_one, ← Int.cast_natCast, hnat] at hprod
  rw [← Int.cast_natCast, hnat] at hh
  have hh5 : 5 ≤ h := (le_max_right H 5).trans hh
  have hγhpos : 0 < γ * h := mul_pos hγ (by linarith only [hh5])
  refine ⟨(le_max_left H 5).trans hh, hh5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : Real.sqrt (γ * h) ≤ cflat / 2 := (Real.sqrt_le_left (half_pos hc).le).2 hprod
    rw [Real.rpow_neg hγhpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hγhpos)).2 (by linarith only [hs])
  · have hs := Real.sqrt_le_sqrt (hd.trans (min_le_left ..))
    rw [Real.sqrt_sq (inv_nonneg.2 hD.le)] at hs
    rw [mul_comm]
    exact (le_inv_mul_iff₀' hD).1 (by simpa only [mul_one] using hs : _ ≤ D⁻¹ * 1)
  · have hd' : 0 < 20 * (Δ : ℝ) := by positivity
    apply (le_div_iff₀ hd').2
    have hh := (le_inv_mul_iff₀' (mul_pos hd' hCt)).1 (by simpa only [mul_one] using ht.trans (min_le_left ..) :
      γ ≤ (20 * (Δ : ℝ) * Ct)⁻¹ * 1)
    linarith only [hh]
  · exact (le_div_iff₀' hCb).1 (hb.trans (min_le_left ..))
  · have hγhalf : γ ≤ 1 / 2 := hγh'.trans (hγhmax.trans (by norm_num))
    have hlog : Real.log 2 ≤ |Real.log γ| := by
      have hh := Real.log_le_log hγ hγhalf
      rw [one_div, Real.log_inv] at hh
      simpa only [neg_neg] using (neg_le_neg hh).trans (neg_le_abs _)
    have hsmall := (le_div_iff₀ hE).1 (he.trans (min_le_left ..))
    have hexp : 1000 * P + 1 ≤ |Real.log γ| / (8 * CX) / (Cb * γ) := by
      rw [div_div, le_div_iff₀ (by positivity)]
      dsimp [E] at hsmall
      linarith only [hsmall, hlog]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (|Real.log γ| / (8 * CX) / (Cb * γ)), hexp]
  · refine (Real.rpow_le_rpow hγ.le (hp.trans (min_le_left ..)) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hq₁.le]
    norm_num
  · refine (Real.rpow_le_rpow hγ.le (hp.trans (min_le_right ..)) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hq₂.le]
    norm_num

end QuenchedIntermittency
