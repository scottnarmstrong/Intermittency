module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Constants

/-!
# The constants exist

The order of the choices in Step D6.2 of *Quenched intermittency* (`sections/13-bshells.tex:275`): `β`, then
`r₀`, then `J`, then `L_min`, then `q₀(L)` and `c_w`. The constants depend on the lower and upper bounds
`g ≤ G` for the coefficient `γ_g`, on the step constant `C`, on the top constant `Ctop`, on thresholds, on a
constant `K` for the hypotheses of the other steps, and on the constant `CJ J` of the cell readout.
-/

public section

open QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

private theorem logb_four_le {z : ℝ} (hz : 0 < z) : Real.logb 4 z ≤ z := by
  have h4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith only [Real.exp_one_lt_d9]
  rw [Real.logb, div_le_iff₀ (by linarith only [h4])]
  have h1 := Real.log_le_sub_one_of_pos hz
  have h2 := le_mul_of_one_le_right hz.le h4
  linarith only [h1, h2]

/-- The length `q₀(L) = ⌈log₄ (4 C' √L / (C_exc β))⌉ + 1` of the first phase. -/
@[expose] noncomputable def phaseLength (C' Cexc β : ℝ) (L : ℕ) : ℕ :=
  ⌈Real.logb 4 (4 * C' * √L / (Cexc * β))⌉₊ + 1

private theorem phaseLength_spec {C' Cexc β : ℝ} (hC' : 0 < C') (hCexc : 0 < Cexc) (hβ : 0 < β)
    {L : ℕ} (hL : 1 ≤ L) :
    (phaseLength C' Cexc β L : ℝ) ≤ (4 * C' / (Cexc * β) + 2) * L ∧
      ∀ s : ℝ, 0 ≤ s → ((4 : ℝ) ^ phaseLength C' Cexc β L)⁻¹ * (C' * (L * √L * s)) ≤
        Cexc * (β * L * s) / 3 := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hq1 : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.2 hl
  have hql : √(L : ℝ) ≤ L := Real.sqrt_le_self_iff.2 (Or.inr hl)
  have hq0 : 0 < √(L : ℝ) := zero_lt_one.trans_le hq1
  set z := 4 * C' * √L / (Cexc * β) with hz
  have hz0 : 0 < z := by positivity
  constructor
  · have h1 : (⌈Real.logb 4 z⌉₊ : ℝ) ≤ z + 1 :=
      (Nat.cast_le.2 (Nat.ceil_mono (logb_four_le hz0))).trans (Nat.ceil_lt_add_one hz0.le).le
    have h2 : z ≤ 4 * C' / (Cexc * β) * L := by
      rw [hz, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hql (by positivity)
    rw [phaseLength, Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2, hl]
  · intro s hs
    have h1 : z ≤ (4 : ℝ) ^ phaseLength C' Cexc β L := by
      rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hz0, phaseLength,
        Nat.cast_add, Nat.cast_one]
      linarith only [Nat.le_ceil (Real.logb 4 z)]
    have h2 : ((4 : ℝ) ^ phaseLength C' Cexc β L)⁻¹ ≤ z⁻¹ := inv_anti₀ hz0 h1
    calc _ ≤ z⁻¹ * (C' * (L * √L * s)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Cexc * (β * L * s) / 4 := by rw [hz]; field_simp
      _ ≤ _ := by
        have : 0 ≤ Cexc * (β * L * s) := by positivity
        linarith only [this]

/-- The gain is comparable to `J x_L`. -/
private theorem mainGain_bounds {d : ℕ} {g g' G β γ : ℝ} {r₀ J L : ℕ} (hg : 0 < g) (h1 : g ≤ g')
    (h2 : g' ≤ G) (hβ : 0 < β) (hβ1 : β ≤ 1) (hJ : 2 * quadJ₀ d + 4 ≤ J)
    (hL : 2 * (r₀ + quadM d + J) + 4 ≤ L) :
    g / 4 * J * growthScale β L γ ≤ mainGain d g' β r₀ J L γ ∧
      mainGain d g' β r₀ J L γ ≤ G * J * (L * √γ) := by
  have hJ' : 2 * (quadJ₀ d : ℝ) + 4 ≤ J := by exact_mod_cast hJ
  have hL' : 2 * ((r₀ : ℝ) + quadM d + J) + 4 ≤ L := by exact_mod_cast hL
  have hj : (0 : ℝ) ≤ quadJ₀ d := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ quadM d := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hs : 0 ≤ β * √γ := by positivity
  have hg' : 0 < g' := hg.trans_le h1
  have a1 : (J : ℝ) / 2 ≤ (J : ℝ) - quadJ₀ d - 2 := by linarith only [hJ']
  have a2 : (J : ℝ) - quadJ₀ d - 2 ≤ J := by linarith only [hj]
  have b1 : (L : ℝ) / 2 ≤ effLength d r₀ J L := by rw [effLength]; linarith only [hL', hj]
  have b2 : effLength d r₀ J L ≤ L := by rw [effLength]; linarith only [hJ', hj, hm, hr]
  have a0 : (0 : ℝ) ≤ (J : ℝ) / 2 := by positivity
  have b0 : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
  rw [mainGain, growthScale]
  constructor
  · calc _ = g * ((J : ℝ) / 2) * ((L : ℝ) / 2) * (β * √γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h1 a1 a0 hg'.le) b1 b0
        (mul_nonneg hg'.le (a0.trans a1))) hs
  · calc _ ≤ G * J * L * (β * √γ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h2 a2 (a0.trans a1)
            (hg'.le.trans h2)) b2 (b0.trans b1) (mul_nonneg (hg'.le.trans h2) (Nat.cast_nonneg J))) hs
      _ = β * (G * J * (L * √γ)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by
        have := hg'.le.trans h2
        positivity) hβ1

/-- **The choice of the constants in Step D6.2.** The conclusions are the hypotheses of
`slope_recursion` for the coefficients of (e.bsD.exc), (e.bsD.slope) and (e.bsD.gain), with
`X = 8 C x_L` and `D = max (Ctop, 8 C) L^{3/2} √γ`. -/
theorem exists_growth_constants (d : ℕ) {g G C : ℝ} (hg : 0 < g) (hC : 1 ≤ C)
    (Ctop K : ℝ) (R₁ J₁ L₁ : ℕ) (CJ : ℕ → ℝ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ ∃ r₀ : ℕ, R₁ ≤ r₀ ∧ ∃ J : ℕ, J₁ ≤ J ∧ quadJ₀ d + 4 ≤ J ∧
    ∃ Lmin : ℕ, 1 ≤ Lmin ∧ L₁ ≤ Lmin ∧ r₀ + quadM d + J + 2 ≤ Lmin ∧
    ∃ cw : ℝ, 0 < cw ∧ cw ≤ 1 ∧ ∀ L : ℕ, Lmin ≤ L → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ →
      let x := growthScale β L γ
      let D := max Ctop (8 * C) * (L * √L * √γ)
      let q₀ := phaseLength (max Ctop (8 * C)) (8 * C) β L
      K * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1 ∧
      CJ J * (8 * C * x) ^ (1 / 4 : ℝ) ≤ 1 / 2 ∧
      0 ≤ x ∧ 8 * C * x ≤ D ∧ D ≤ 1 ∧ ((4 : ℝ) ^ q₀)⁻¹ * D ≤ 8 * C * x / 3 ∧
      (∀ t, 0 ≤ t → t ≤ D → excCoeff d C β J L γ t ≤ t / 8 + 3 / 8 * (8 * C * x)) ∧
      (∀ t, 0 ≤ t → t ≤ D → slopeCoeff d C β J L γ t ≤ 1 / (100 * q₀)) ∧
      ∀ g' : ℝ, g ≤ g' → g' ≤ G →
        let μ := mainGain d g' β r₀ J L γ
        g / 4 * J * x ≤ μ ∧ μ ≤ 1 / 4 ∧
        ∀ t, 0 ≤ t → t ≤ 8 * C * x → gainCoeff d C β r₀ J L γ μ t ≤ μ / 16 := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set ε := g / 10000 with hε
  have hε0 : 0 < ε := by positivity
  -- `β`
  set β := min (1 / 4) (ε / C) with hβ
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ4 : β ≤ 1 / 4 := min_le_left _ _
  have hβ1 : β ≤ 1 := hβ4.trans (by norm_num)
  have hβε : C * β ^ 2 ≤ ε := by
    have h1 : C * β ≤ ε := by
      rw [mul_comm, ← le_div_iff₀ hC0]
      exact min_le_right _ _
    nlinarith only [h1, hβ0, hβ1, hC0, mul_nonneg hC0.le hβ0.le,
      mul_nonneg (mul_nonneg hC0.le hβ0.le) (sub_nonneg.2 hβ1)]
  refine ⟨β, hβ0, hβ4, ?_⟩
  -- `r₀`
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt (C / ε) (by norm_num : (1 : ℝ) < 3)
  set r₀ := max R₁ k₁
  have hr₀ : C * ((3 : ℝ) ^ r₀)⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hε0]
    exact hk₁.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  refine ⟨r₀, le_max_left _ _, ?_⟩
  -- `J`
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (8 * C) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨k₃, hk₃⟩ := exists_nat_ge (C * (8 * C + 1) / ε)
  set J := max J₁ (max (2 * quadJ₀ d + 4) (max k₂ k₃))
  have hJ₁ : J₁ ≤ J := le_max_left _ _
  have hJ₂ : 2 * quadJ₀ d + 4 ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJk₂ : k₂ ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJk₃ : k₃ ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJ3 : C * ((3 : ℝ) ^ J)⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := hk₂.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hJk₂)
    linarith only [this]
  have hJε : C * (8 * C + 1) ≤ ε * J := by
    rw [mul_comm ε, ← div_le_iff₀ hε0]
    exact hk₃.trans (by exact_mod_cast hJk₃)
  have hj1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  refine ⟨J, hJ₁, by omega, ?_⟩
  -- `L_min`
  set W := volumeLoss d J with hWdef
  have hW0 : 0 < W := zero_lt_one.trans_le (one_le_volumeLoss d J)
  set B := (√J + W) / β + C * W / (ε * β) + C * J / ε with hB
  have hB1 : 0 ≤ (√J + W) / β := by positivity
  have hB2 : 0 ≤ C * W / (ε * β) := by positivity
  have hB3 : 0 ≤ C * J / ε := by positivity
  obtain ⟨k₄, hk₄⟩ := exists_nat_ge (B ^ 2)
  refine ⟨max L₁ (max (2 * (r₀ + quadM d + J) + 4) k₄), ?_, le_max_left _ _, ?_, ?_⟩
  · have := (le_max_left (2 * (r₀ + quadM d + J) + 4) k₄).trans (le_max_right L₁ _)
    omega
  · have := (le_max_left (2 * (r₀ + quadM d + J) + 4) k₄).trans (le_max_right L₁ _)
    omega
  -- `c_w`
  set C' := max Ctop (8 * C) with hC'
  have hC'8 : 8 * C ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith only [hC'8, hC0]
  set Q := 4 * C' / (8 * C * β) + 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set c := 2 * (|CJ J| + 1) with hc
  have hc0 : 0 < c := by positivity
  set k := ![|K|, 4 * (|G| * J), C', 729 * W * C' / β,
    100 * Q * C * (C' + J + W + 729 * W), C * (1 + J) / ε, 5832 * C ^ 2 * W / ε,
    8 * C * c ^ 4] with hk
  have hk0 : ∀ i, 0 ≤ k i := by
    intro i
    fin_cases i <;> simp only [hk] <;> dsimp <;> positivity
  obtain ⟨cw, hcw0, hcw1, hwin⟩ := exists_window (∑ i, k i)
  refine ⟨cw, hcw0, hcw1, ?_⟩
  intro L hLmin γ hγ hγ1 hLγ x D q₀
  have hLa : 2 * (r₀ + quadM d + J) + 4 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hLmin
  have hLb : k₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLmin
  have hL1 : 1 ≤ L := by omega
  have hl1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hs := Real.sqrt_nonneg γ
  have hBL : B ≤ √L := Real.le_sqrt_of_sq_le (hk₄.trans (by exact_mod_cast hLb))
  have hsqL : √(L : ℝ) ≤ L := Real.sqrt_le_self_iff.2 (Or.inr hl1)
  set Y := (L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hw (i : Fin 8) : k i * Y ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hk0 j) (Finset.mem_univ i))
      hY0).trans (hwin L γ hγ hγ1 hLγ)
  have w0 : |K| * Y ≤ 1 := hw 0
  have w1 : 4 * (|G| * J) * Y ≤ 1 := hw 1
  have w2 : C' * Y ≤ 1 := hw 2
  have w3 : 729 * W * C' / β * Y ≤ 1 := hw 3
  have w4 : 100 * Q * C * (C' + J + W + 729 * W) * Y ≤ 1 := hw 4
  have w5 : C * (1 + J) / ε * Y ≤ 1 := hw 5
  have w6 : 5832 * C ^ 2 * W / ε * Y ≤ 1 := hw 6
  have w7 : 8 * C * c ^ 4 * Y ≤ 1 := hw 7
  obtain ⟨b1, b2, b3, -⟩ := size_bounds hL1 (√γ) hs
  have hroot1 : √J + W ≤ β * √L := by
    rw [mul_comm, ← div_le_iff₀ hβ0]; linarith only [hBL, hB, hB2, hB3]
  have hroot2 : C * W ≤ ε * β * √L := by
    rw [mul_comm (ε * β), ← div_le_iff₀ (by positivity)]; linarith only [hBL, hB, hB1, hB3]
  have hJL : C * J ≤ ε * L := by
    rw [mul_comm ε, ← div_le_iff₀ hε0]; linarith only [hBL, hB, hB1, hB2, hsqL]
  have hx0 : 0 ≤ x := by simp only [x, growthScale]; positivity
  have hxY : x ≤ Y := by
    refine le_trans ?_ b2
    simp only [x, growthScale]
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hβ1
  have hD1 : D ≤ 1 := (mul_le_mul_of_nonneg_left b3 hC'0.le).trans w2
  have hXD : 8 * C * x ≤ D := by
    refine mul_le_mul hC'8 ?_ hx0 hC'0.le
    simp only [x, growthScale]
    refine mul_le_mul_of_nonneg_right ?_ hs
    have h1 : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.2 hl1
    have h2 : β ≤ √(L : ℝ) := hβ1.trans h1
    rw [mul_comm β]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
  obtain ⟨hq1, hq2⟩ := phaseLength_spec hC'0 (by positivity : 0 < 8 * C) hβ0 hL1
  refine ⟨(mul_le_mul_of_nonneg_right (le_abs_self K) hY0).trans w0, ?_, hx0, hXD, hD1,
    hq2 _ hs, fun t h0 ht ↦ ?_, fun t _ ht ↦ ?_, fun g' h1 h2 ↦ ?_⟩
  · have h1 : 8 * C * x ≤ (c⁻¹) ^ 4 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      refine le_trans ?_ w7
      have := mul_le_mul_of_nonneg_left hxY (by positivity : 0 ≤ 8 * C * c ^ 4)
      linarith only [this]
    have h2 : (8 * C * x) ^ (1 / 4 : ℝ) ≤ c⁻¹ := by
      refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : (0 : ℝ) ≤ (8 * C * x) ^ (1 / 4 : ℝ) := by positivity
    calc _ ≤ |CJ J| * c⁻¹ := mul_le_mul (le_abs_self _) h2 h3 (abs_nonneg _)
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hc0, hc]
        linarith only
  · refine excCoeff_le hC0.le hL1 hJ3 hroot1 hC'0.le ?_ h0 ht
    rw [div_mul_eq_mul_div, div_le_one hβ0] at w3
    exact w3
  · exact slopeCoeff_le hC0.le hL1 hβ1 hC'0.le (Nat.le_add_left 1 _) hq1 w4 ht (ht.trans hD1)
  · intro μ
    obtain ⟨m1, m2⟩ := mainGain_bounds (d := d) (γ := γ) hg h1 h2 hβ0 hβ1 hJ₂ hLa
    refine ⟨m1, ?_, fun t _ ht ↦ ?_⟩
    · refine m2.trans ?_
      have e1 : G * J * (L * √γ) ≤ |G| * J * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self G) (Nat.cast_nonneg J)) b2
          (by positivity) (by positivity)
      linarith only [e1, w1]
    · refine gainCoeff_le hC0.le hL1 (by omega) hβ0.le hg m1 hβε hr₀ hJε hJL ?_ hroot2 ?_ ht
      · rw [div_mul_eq_mul_div, div_le_one hε0] at w5
        refine le_trans ?_ w5
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC0.le
        have e1 : γ ≤ √γ := Real.le_sqrt_self_iff.2 hγ1
        have e2 : γ * (L + J) ≤ √γ * (L + J) := mul_le_mul_of_nonneg_right e1 (by positivity)
        have e3 := mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg (α := ℝ) J)
        linarith only [e2, e3, b2]
      · rw [div_mul_eq_mul_div, div_le_one hε0] at w6
        exact w6

end QuenchedIntermittency.QuadrupoleGrowth
