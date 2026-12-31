module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.IterSeq.Basic

/-! # Iteration of the excess with a load (Lemma 13.3)

Source: `sections/14-forced.tex:78-88`: the second assertion of AZ Lemma 9.4(a) on the cubes
`x + □_r`, `l ≤ r ≤ l + b`, for the errors `η (T + |∇ℓ_r|)`, where `T` is any upper bound of the
oscillation on the largest cube. The part `η T` carries the load: the paper divides `θ^ν` by
`M_* = T` and has the error `η (1 + |∇ℓ_r|)`. For `T = M(x + □_{l+b}; F)` and an error `η |∇ℓ_r|`
this is `Dimension.Local.exists_cube_chain_bound`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The weights `ϑ^{r-l}` of the errors sum to at most `(1 - ϑ)⁻¹`. -/
private theorem weight_sum_le {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) (l : ℤ) (k b : ℕ) :
    ∑ r ∈ Finset.Icc (l + k) (l + b), ϑ ^ (r - l) ≤ (1 - ϑ)⁻¹ := by
  have hsub : Finset.Icc (l + k) (l + b) ⊆ (Finset.range (b + 1)).image fun n : ℕ ↦ l + n := by
    intro r hr
    have h := Finset.mem_Icc.1 hr
    exact Finset.mem_image.2 ⟨(r - l).toNat, Finset.mem_range.2 (by lia), by lia⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  rw [Finset.sum_image fun _ _ _ _ h ↦ by simpa using h]
  simp only [add_sub_cancel_left, zpow_natCast]
  rw [geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith))
    (by linarith [pow_pos h0 (b + 1)])

/-- AZ's iteration lemma for the errors `η (T + ‖ξ r‖)`, `T > 0`, with a small sum. -/
private theorem exists_seq_chain (k : ℕ) (hk : 1 ≤ k) (ϑ : ℝ) (h0 : 0 < ϑ) (h1 : ϑ < 1)
    (K C₀ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : ℤ) (b : ℕ)
      (E : ℤ → ℝ) (ξ : ℤ → V) (η T : ℝ), 0 ≤ η → 0 < T → A * (b * η) ≤ 1 →
      (∀ r ∈ Finset.Icc l (l + b), 0 ≤ E r) →
      (∀ r ∈ Finset.Ioc l (l + b), ‖ξ (r - 1) - ξ r‖ ≤ C₀ * E r) →
      (∀ r ∈ Finset.Ioc l (l + b), E (r - 1) ≤ K * E r) →
      (∀ r ∈ Finset.Icc (l + k) (l + b), E (r - k) ≤ ϑ ^ k * E r + η * (T + ‖ξ r‖)) →
      E (l + b) ≤ T → ‖ξ (l + b)‖ ≤ 14 * T →
      (∀ r ∈ Finset.Icc l (l + b), ‖ξ r‖ ≤ 48 * A * T ∧ E r ≤ 49 * A * T) ∧
        E l ≤ 48 * A ^ 2 * (1 - ϑ)⁻¹ * (ϑ ^ b + η) * T := by
  obtain ⟨A, hA, H⟩ := TwoLevel.exists_iterSeq_bound k hk ϑ h0 h1 K C₀
  have hA0 : 0 < A := by linarith
  have hg : 1 ≤ (1 - ϑ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  refine ⟨A, hA, fun l b E ξ η T hη hT hsmall hE hξ hK hstep htopE htopξ ↦ ?_⟩
  have hTi : 0 < T⁻¹ := inv_pos.2 hT
  have hnorm (n : ℤ) : ‖T⁻¹ • ξ n‖ = T⁻¹ * ‖ξ n‖ := by rw [norm_smul, Real.norm_of_nonneg hTi.le]
  have hscale {X Y : ℝ} (h : X ≤ Y) : T⁻¹ * X ≤ T⁻¹ * Y := mul_le_mul_of_nonneg_left h hTi.le
  have hTT : T⁻¹ * T = 1 := inv_mul_cancel₀ hT.ne'
  obtain ⟨a₁, a₂, a₃⟩ := H l (l + b) (by lia) (fun r ↦ T⁻¹ * E r) (fun _ ↦ η) (fun r ↦ T⁻¹ • ξ r)
    (fun r hr ↦ mul_nonneg hTi.le (hE r hr)) (fun _ _ ↦ hη)
    (fun r hr ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hTi.le]
      linarith only [hscale (hξ r hr)])
    (fun r hr ↦ by linarith only [hscale (hK r hr)])
    (fun r hr ↦ by
      rw [hnorm]
      have h := hscale (hstep r hr)
      have e : T⁻¹ * (η * (T + ‖ξ r‖)) = η * (T⁻¹ * T + T⁻¹ * ‖ξ r‖) := by ring
      rw [mul_add, e, hTT] at h
      linarith only [h])
  simp only [hnorm, ← Finset.sum_mul, add_sub_cancel_left, zpow_natCast] at a₁ a₂ a₃
  set ς : ℝ := ∑ _r ∈ Finset.Icc (l + k) (l + b), η with hς
  have hς0 : 0 ≤ ς := Finset.sum_nonneg fun _ _ ↦ hη
  have hςb : ς ≤ b * η := by
    rw [hς, Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by lia : (l + b + 1 - (l + k)).toNat ≤ b)) hη
  have hAς : A * ς ≤ 1 := (mul_le_mul_of_nonneg_left hςb hA0.le).trans hsmall
  have hE1 : T⁻¹ * E (l + b) ≤ 1 := (hscale htopE).trans_eq hTT
  have hξ1 : T⁻¹ * ‖ξ (l + b)‖ ≤ 14 := (hscale htopξ).trans_eq (by linarith only [hTT])
  set P := A * (1 + T⁻¹ * ‖ξ (l + b)‖ + T⁻¹ * E (l + b)) * Real.exp (A * ς)
  have hP : P ≤ 48 * A := by
    have he : Real.exp (A * ς) ≤ 3 :=
      (Real.exp_le_exp.2 hAς).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    calc P ≤ A * 16 * 3 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hE1, hξ1])
          hA0.le) he (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hback {X c : ℝ} (h : T⁻¹ * X ≤ c) : X ≤ c * T := by
    rwa [inv_mul_le_iff₀ hT, mul_comm] at h
  have hl : l ∈ Finset.Icc l (l + b) := Finset.mem_Icc.2 ⟨le_rfl, by lia⟩
  have hP0 : 0 ≤ P := by
    linarith only [a₁ l hl, mul_nonneg hTi.le (norm_nonneg (ξ l))]
  refine ⟨fun r hr ↦ ⟨hback (by linarith only [a₁ r hr, hP]), hback ?_⟩, hback ?_⟩
  · have hs := Finset.single_le_sum (f := fun r ↦ T⁻¹ * E r)
      (fun r hr ↦ mul_nonneg hTi.le (hE r hr)) hr
    have h2 : A * (T⁻¹ * E (l + b)) ≤ A := mul_le_of_le_one_right hA0.le hE1
    have h3 : P * (A * ς) ≤ P := mul_le_of_le_one_right hP0 hAς
    linarith only [a₃, hs, h2, h3, hP, norm_nonneg (T⁻¹ • ξ l - T⁻¹ • ξ (l + b))]
  · have h2 : ϑ ^ b * (T⁻¹ * E (l + b)) ≤ ϑ ^ b := mul_le_of_le_one_right (by positivity) hE1
    have h3 : P * ((∑ r ∈ Finset.Icc (l + k) (l + b), ϑ ^ (r - l)) * η) ≤
        48 * A * ((1 - ϑ)⁻¹ * η) :=
      mul_le_mul hP (mul_le_mul_of_nonneg_right (weight_sum_le h0 h1 l k b) hη)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hη) (by positivity)
    have h4 : 1 ≤ 48 * A * (1 - ϑ)⁻¹ := one_le_mul_of_one_le_of_one_le (by linarith) hg
    calc T⁻¹ * E l ≤ A * (ϑ ^ b + 48 * A * ((1 - ϑ)⁻¹ * η)) :=
          a₂.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hA0.le)
      _ ≤ A * (48 * A * (1 - ϑ)⁻¹ * ϑ ^ b + 48 * A * ((1 - ϑ)⁻¹ * η)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) h4
      _ = _ := by ring

/-- **AZ Lemma 9.4(a), second assertion, on `x + □_r`, `l ≤ r ≤ l + b`, with a load.** Let `T` bound
`M(x + □_{l+b}; F)` and let `(c r, ξ r)` be the affine function closest to `F` in `L²(x + □_r)`. If
`E(F, x + □_{r-k}) ≤ ϑ^k E(F, x + □_r) + η (T + |ξ_r|)` for `l + k ≤ r ≤ l + b` and `C b η ≤ 1`,
then `|ξ_r| + M(x + □_r; F) ≤ C T` for all `r`, and `E(F, x + □_l) ≤ C (ϑ^b + η) T`. -/
theorem foCube_chain (d k : ℕ) (hk : 1 ≤ k) (ϑ : ℝ) (h0 : 0 < ϑ) (h1 : ϑ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) (l : ℤ) (b : ℕ) (F : Vec d → ℝ),
      MemLp F 2 (volume.restrict (cube x (l + b))) →
      ∀ (c : ℤ → ℝ) (ξ : ℤ → Vec d),
      (∀ r ∈ Finset.Icc l (l + b), IsAffineMinimizer (cube x r) F (c r) (ξ r)) →
      ∀ η T : ℝ, 0 ≤ η → C * (b * η) ≤ 1 → cubeOscillation (cube x (l + b)) (l + b) F ≤ T →
      (∀ r ∈ Finset.Icc (l + k) (l + b), affineExcessScaled (r - k) (cube x (r - k)) F ≤
        ϑ ^ k * affineExcessScaled r (cube x r) F + η * (T + vecNorm (ξ r))) →
      (∀ r ∈ Finset.Icc l (l + b), vecNorm (ξ r) + cubeOscillation (cube x r) r F ≤ C * T) ∧
        affineExcessScaled l (cube x l) F ≤ C * (ϑ ^ b + η) * T := by
  set K : ℝ := (3 : ℝ) ^ (1 + (d : ℝ) / 2) with hK
  obtain ⟨A, hA, H⟩ := exists_seq_chain k hk ϑ h0 h1 K (14 * K)
  have hg : 1 ≤ (1 - ϑ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hAA : A ≤ A ^ 2 * (1 - ϑ)⁻¹ := (le_self_pow₀ hA two_ne_zero).trans
    (le_mul_of_one_le_right (sq_nonneg A) hg)
  have hC : 145 * A ≤ 145 * A ^ 2 * (1 - ϑ)⁻¹ := by linarith only [hAA]
  refine ⟨145 * A ^ 2 * (1 - ϑ)⁻¹, by linarith only [hC, hA],
    fun x l b F hF c ξ hmin η T hη hsmall hT hstep ↦ ?_⟩
  set C := 145 * A ^ 2 * (1 - ϑ)⁻¹
  have hC0 : 0 < C := by linarith only [hC, hA]
  have hsub {r : ℤ} (hr : r ≤ l + b) : MemLp F 2 (volume.restrict (cube x r)) :=
    hF.mono_measure (Measure.restrict_mono (TwoLevel.chainA_cube_subset x hr) le_rfl)
  have hE (r : ℤ) : 0 ≤ affineExcessScaled r (cube x r) F :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
  have hM (r : ℤ) : 0 ≤ cubeOscillation (cube x r) r F :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hfac (r : ℤ) : (3 : ℝ) ^ (r - (r - 1)) *
      Real.sqrt ((volume (cube x r)).toReal / (volume (cube x (r - 1))).toReal) = K := by
    rw [TwoLevel.three_zpow_mul_sqrt_volume_cube, hK]
    push_cast
    ring_nf
  have hpyth (r : ℤ) (hr : r ∈ Finset.Icc l (l + b)) :=
    TwoLevel.two_pyth (TwoLevel.isBox_cube x r) (hsub (Finset.mem_Icc.1 hr).2) (hmin r hr)
  simp only [← vecNorm_sq_eq_vecNormSq] at hpyth
  have htop := (hpyth (l + b) (Finset.mem_Icc.2 ⟨by lia, le_rfl⟩)).1
  -- the bounds with `T` replaced by any larger number
  have key (S : ℝ) (hS : T < S) :
      (∀ r ∈ Finset.Icc l (l + b), vecNorm (ξ r) + cubeOscillation (cube x r) r F ≤ C * S) ∧
        affineExcessScaled l (cube x l) F ≤ C * (ϑ ^ b + η) * S := by
    have hS0 : 0 < S := ((hM _).trans hT).trans_lt hS
    have hMS := hT.trans hS.le
    have h := H (V := EuclideanSpace ℝ (Fin d)) l b (fun r ↦ affineExcessScaled r (cube x r) F)
      (fun r ↦ WithLp.toLp 2 (ξ r)) η S hη hS0 ?_ (fun r _ ↦ hE r) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      (fun r hr ↦ (hstep r hr).trans ?_) ?_ ?_
    · obtain ⟨hall, hlast⟩ := h
      refine ⟨fun r hr ↦ ?_, hlast.trans ?_⟩
      · have h2 : vecNorm (ξ r) ≤ _ ∧ _ := hall r hr
        have h3 : cubeOscillation (cube x r) r F ≤
            affineExcessScaled r (cube x r) F + vecNorm (ξ r) := by
          refine le_of_sq_le_sq ?_ (add_nonneg (hE r) (vecNorm_nonneg _))
          linarith only [(hpyth r hr).2, mul_nonneg (hE r) (vecNorm_nonneg (ξ r)),
            sq_nonneg (vecNorm (ξ r)),
            add_sq (affineExcessScaled r (cube x r) F) (vecNorm (ξ r))]
        linarith only [h2.1, h2.2, h3, mul_le_mul_of_nonneg_right hC hS0.le]
      · have : 0 ≤ A ^ 2 * (1 - ϑ)⁻¹ * (ϑ ^ b + η) * S := by positivity
        linarith only [this]
    · have : 0 ≤ b * η := by positivity
      exact (mul_le_mul_of_nonneg_right (by linarith only [hC, hA]) this).trans hsmall
    · obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.1 hr
      have h2 := TwoLevel.vecNorm_slope_sub_le_of_subset_box (TwoLevel.isBox_cube x r)
        (TwoLevel.isBox_cube x (r - 1)) (TwoLevel.chainA_cube_subset x (by lia)) (hsub hr2)
        (hmin r (Finset.mem_Icc.2 ⟨hr1.le, hr2⟩)) (hmin (r - 1) (Finset.mem_Icc.2 ⟨by lia, by lia⟩))
      rwa [hfac, ← mul_assoc] at h2
    · obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.1 hr
      have h2 := TwoLevel.excess_le_of_subset_box (TwoLevel.isBox_cube x r)
        (TwoLevel.isBox_cube x (r - 1)) (TwoLevel.chainA_cube_subset x (by lia)) (hsub hr2)
      rwa [hfac] at h2
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hS.le le_rfl) hη)
    · refine le_trans (le_of_sq_le_sq ?_ (hM _)) hMS
      linarith only [htop, sq_nonneg (vecNorm (ξ (l + b)))]
    · change vecNorm (ξ (l + b)) ≤ 14 * S
      refine le_trans (le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (hM (l + b))))
        (mul_le_mul_of_nonneg_left hMS (by norm_num))
      linarith only [htop, sq_nonneg (affineExcessScaled (l + b) (cube x (l + b)) F),
        sq_nonneg (cubeOscillation (cube x (l + b)) (l + b) F),
        mul_pow 14 (cubeOscillation (cube x (l + b)) (l + b) F) 2]
  have hlim {X c : ℝ} (hc : 0 < c) (h : ∀ S, T < S → X ≤ c * S) : X ≤ c * T := by
    rw [← div_le_iff₀' hc]
    exact le_of_forall_gt_imp_ge_of_dense fun S hS ↦ (div_le_iff₀' hc).2 (h S hS)
  exact ⟨fun r hr ↦ hlim hC0 fun S hS ↦ (key S hS).1 r hr,
    hlim (mul_pos hC0 (by positivity)) fun S hS ↦ (key S hS).2⟩

end ScalarMultifractal.Forced
