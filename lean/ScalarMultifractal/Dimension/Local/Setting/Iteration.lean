module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.IterSeq.Basic

/-! # Iteration of the excess along concentric cubes with a constant error (Section 5.4)

Source: `sections/05-dimension.tex:131-142`: the second assertion of AZ Lemma 9.4(a) on the cubes
`x + □_r`, `l ≤ r ≤ l + b`, with the step `k`, the ratio `ϑ` and the constant error `η`, for errors
proportional to the slope. The paper applies AZ's lemma to `F/M(V;F)`; here the sequences of excesses
and slopes are divided by any `T > S`, `S = |∇ℓ(F,V)| + E(F,V)`, and `T ↓ S`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- A bound by `c T` for every `T > S` is a bound by `c S`. -/
private theorem le_mul_of_forall_gt {X c S : ℝ} (hc : 0 ≤ c) (h : ∀ T, S < T → X ≤ c * T) :
    X ≤ c * S := by
  by_contra! hlt
  have hc1 : 0 < c + 1 := by linarith
  have hr : 0 < (X - c * S) / (c + 1) := div_pos (sub_pos.2 hlt) hc1
  have h1 := h (S + (X - c * S) / (c + 1) / 2) (by linarith)
  have h2 : (c + 1) * ((X - c * S) / (c + 1)) = X - c * S := mul_div_cancel₀ _ hc1.ne'
  nlinarith only [h1, h2, hr, hlt]

/-- The geometric sum over the scales above the first block. -/
private theorem sum_zpow_le {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) (l : ℤ) (k b : ℕ) :
    ∑ r ∈ Finset.Icc (l + k) (l + b), ϑ ^ (r - l) ≤ (1 - ϑ)⁻¹ := by
  have hinj : Set.InjOn (fun r : ℤ ↦ (r - l).toNat) (Finset.Icc (l + k) (l + b) : Set ℤ) := by
    intro r hr r' hr' e
    simp only [Finset.coe_Icc, Set.mem_Icc] at hr hr' e
    lia
  calc _ = ∑ r ∈ Finset.Icc (l + k) (l + b), ϑ ^ (r - l).toNat := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg (by have := (Finset.mem_Icc.1 hr).1; lia)]
    _ = ∑ n ∈ (Finset.Icc (l + k) (l + b)).image fun r : ℤ ↦ (r - l).toNat, ϑ ^ n :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑' n : ℕ, ϑ ^ n :=
        (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun _ _ ↦ by positivity
    _ = _ := tsum_geometric_of_lt_one h0.le h1

/-- The iteration lemma on sequences, for a constant error `η` proportional to the slope. -/
private theorem exists_iterSeq_homogeneous (k : ℕ) (hk : 1 ≤ k) (ϑ : ℝ) (h0 : 0 < ϑ) (h1 : ϑ < 1)
    (K C₀ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : ℤ) (b : ℕ)
      (E : ℤ → ℝ) (ξ : ℤ → V) (η : ℝ), 0 ≤ η → C * (b * η) ≤ 1 →
      (∀ r ∈ Finset.Icc l (l + b), 0 ≤ E r) →
      (∀ r ∈ Finset.Ioc l (l + b), ‖ξ (r - 1) - ξ r‖ ≤ C₀ * E r) →
      (∀ r ∈ Finset.Ioc l (l + b), E (r - 1) ≤ K * E r) →
      (∀ r ∈ Finset.Icc (l + k) (l + b), E (r - k) ≤ ϑ ^ k * E r + η * ‖ξ r‖) →
      let S := ‖ξ (l + b)‖ + E (l + b)
      (∀ r ∈ Finset.Icc l (l + b), ‖ξ r‖ + E r ≤ C * S) ∧ E l ≤ C * (ϑ ^ b + η) * S := by
  obtain ⟨A, hA, H⟩ := TwoLevel.exists_iterSeq_bound k hk ϑ h0 h1 K C₀
  have hg : 1 ≤ (1 - ϑ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hA0 : 0 < A := by linarith
  refine ⟨13 * A ^ 2 * (1 - ϑ)⁻¹, ?_, fun {V} _ _ l b E ξ η hη hsmall hE hξ hK hstep ↦ ?_⟩
  · nlinarith only [hA, hg, mul_le_mul (one_le_pow₀ hA : 1 ≤ A ^ 2) hg zero_le_one (by positivity)]
  have hCA : 13 * A ≤ 13 * A ^ 2 * (1 - ϑ)⁻¹ := by
    have : A ≤ A ^ 2 * (1 - ϑ)⁻¹ := by
      nlinarith only [hA, hg, mul_le_mul_of_nonneg_left hg (sq_nonneg A)]
    linarith
  set C := 13 * A ^ 2 * (1 - ϑ)⁻¹ with hC
  intro S
  have hlb : l ≤ l + b := by lia
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (hE _ (Finset.mem_Icc.2 ⟨hlb, le_rfl⟩))
  -- the bounds with `S` replaced by any larger number `T`
  have key (T : ℝ) (hT : S < T) :
      (∀ r ∈ Finset.Icc l (l + b), ‖ξ r‖ + E r ≤ C * T) ∧ E l ≤ C * (ϑ ^ b + η) * T := by
    have hT0 : 0 < T := hS.trans_lt hT
    have hnorm (v : V) : ‖T⁻¹ • v‖ = T⁻¹ * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT0.le)]
    have hTi : 0 < T⁻¹ := inv_pos.2 hT0
    obtain ⟨h2, h3, h4⟩ := H l (l + b) hlb (fun r ↦ T⁻¹ * E r) (fun _ ↦ η) (fun r ↦ T⁻¹ • ξ r)
      (fun r hr ↦ mul_nonneg hTi.le (hE r hr)) (fun _ _ ↦ hη)
      (fun r hr ↦ by
        rw [← smul_sub, hnorm, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hξ r hr) hTi.le)
      (fun r hr ↦ by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hK r hr) hTi.le)
      (fun r hr ↦ by
        rw [hnorm]
        have := mul_le_mul_of_nonneg_left (hstep r hr) hTi.le
        linarith only [this, hη])
    simp only [hnorm, Finset.sum_const, nsmul_eq_mul, add_sub_cancel_left, zpow_natCast,
      ← Finset.sum_mul] at h2 h3 h4
    set N : ℝ := ((Finset.Icc (l + k) (l + b)).card : ℝ) with hN
    have hNb : N ≤ b := by
      rw [hN, Int.card_Icc]
      exact_mod_cast (by lia : (l + b + 1 - (l + k)).toNat ≤ b)
    have hς0 : 0 ≤ N * η := mul_nonneg (Nat.cast_nonneg _) hη
    have hς : A * (N * η) ≤ 1 := by
      have h5 : N * η ≤ b * η := mul_le_mul_of_nonneg_right hNb hη
      nlinarith only [h5, hς0, hsmall, hCA, hA0, mul_le_mul_of_nonneg_left h5 hA0.le,
        mul_le_mul_of_nonneg_right hCA (hς0.trans h5)]
    have hexp : Real.exp (A * (N * η)) ≤ 3 :=
      (Real.exp_le_exp.2 hς).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hST : T⁻¹ * ‖ξ (l + b)‖ + T⁻¹ * E (l + b) ≤ 1 := by
      rw [← mul_add, inv_mul_le_one₀ hT0]
      exact hT.le
    have hE1 : T⁻¹ * E (l + b) ≤ 1 := by
      linarith only [hST, mul_nonneg hTi.le (norm_nonneg (ξ (l + b)))]
    set P := A * (1 + T⁻¹ * ‖ξ (l + b)‖ + T⁻¹ * E (l + b)) * Real.exp (A * (N * η)) with hP
    have hP6 : P ≤ 6 * A := by
      calc P ≤ A * 2 * 3 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hST]) hA0.le) hexp
              (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hP0 : 0 ≤ P := by
      have := h2 l (Finset.mem_Icc.2 ⟨le_rfl, hlb⟩)
      linarith only [this, mul_nonneg hTi.le (norm_nonneg (ξ l))]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · have h5 := h2 r hr
      have h6 : T⁻¹ * E r ≤ 7 * A := by
        have hs := Finset.single_le_sum (f := fun r ↦ T⁻¹ * E r)
          (fun r hr ↦ mul_nonneg hTi.le (hE r hr)) hr
        have hn := norm_nonneg (T⁻¹ • ξ l - T⁻¹ • ξ (l + b))
        have hPς : A * (P * (N * η)) ≤ 6 * A := by
          calc A * (P * (N * η)) = P * (A * (N * η)) := by ring
            _ ≤ P * 1 := mul_le_mul_of_nonneg_left hς hP0
            _ ≤ 6 * A := by linarith only [hP6]
        have hAE : A * (T⁻¹ * E (l + b)) ≤ A := mul_le_of_le_one_right hA0.le hE1
        rw [mul_add] at h4
        linarith only [h4, hs, hn, hPς, hAE]
      have h7 : T⁻¹ * (‖ξ r‖ + E r) ≤ C := by
        rw [mul_add]
        linarith only [h5, h6, hP6, hCA]
      rwa [inv_mul_le_iff₀ hT0, mul_comm] at h7
    · have hsum : 0 ≤ ∑ r ∈ Finset.Icc (l + k) (l + b), ϑ ^ (r - l) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have h5 : P * ((∑ r ∈ Finset.Icc (l + k) (l + b), ϑ ^ (r - l)) * η) ≤
          6 * A * ((1 - ϑ)⁻¹ * η) :=
        mul_le_mul hP6 (mul_le_mul_of_nonneg_right (sum_zpow_le h0 h1 l k b) hη)
          (mul_nonneg hsum hη) (by positivity)
      have h6 : ϑ ^ b * (T⁻¹ * E (l + b)) ≤ ϑ ^ b := mul_le_of_le_one_right (by positivity) hE1
      have h7 : T⁻¹ * E l ≤ C * (ϑ ^ b + η) := by
        calc T⁻¹ * E l ≤ A * (ϑ ^ b + 6 * A * ((1 - ϑ)⁻¹ * η)) :=
              h3.trans (mul_le_mul_of_nonneg_left (add_le_add h6 h5) hA0.le)
          _ = A * ϑ ^ b + 6 * A ^ 2 * (1 - ϑ)⁻¹ * η := by ring
          _ ≤ C * ϑ ^ b + C * η := by
              refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (mul_le_mul_of_nonneg_right ?_ hη)
              rw [hC, mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := by ring
      rwa [inv_mul_le_iff₀ hT0, mul_comm] at h7
  have hC0 : 0 ≤ C := by positivity
  exact ⟨fun r hr ↦ le_mul_of_forall_gt hC0 fun T hT ↦ (key T hT).1 r hr,
    le_mul_of_forall_gt (by positivity) fun T hT ↦ (key T hT).2⟩

/-- **The second assertion of AZ Lemma 9.4(a) on the cubes `x + □_r`, `l ≤ r ≤ l + b`**, with the
step `k`, the ratio `ϑ` and the constant error `η`, read with (e.dm.pyth). With `(c r, ξ r)` the
affine function closest to `F` in `L²(x + □_r)`: if
`E(F, x + □_{r-k}) ≤ ϑ^k E(F, x + □_r) + η |ξ_r|` for `l + k ≤ r ≤ l + b` and `C b η ≤ 1`, then
`|ξ_r| + M(x + □_r; F) ≤ C M(x + □_{l+b}; F)` for all `r`, and
`E(F, x + □_l) ≤ C (ϑ^b + η) M(x + □_{l+b}; F)`. -/
theorem exists_cube_chain_bound (d k : ℕ) (hk : 1 ≤ k) (ϑ : ℝ) (h0 : 0 < ϑ) (h1 : ϑ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) (l : ℤ) (b : ℕ) (F : Vec d → ℝ),
      MemLp F 2 (volume.restrict (cube x (l + b))) →
      ∀ (c : ℤ → ℝ) (ξ : ℤ → Vec d),
      (∀ r ∈ Finset.Icc l (l + b), IsAffineMinimizer (cube x r) F (c r) (ξ r)) →
      ∀ η : ℝ, 0 ≤ η → C * (b * η) ≤ 1 →
      (∀ r ∈ Finset.Icc (l + k) (l + b), affineExcessScaled (r - k) (cube x (r - k)) F ≤
        ϑ ^ k * affineExcessScaled r (cube x r) F + η * vecNorm (ξ r)) →
      (∀ r ∈ Finset.Icc l (l + b), vecNorm (ξ r) + cubeOscillation (cube x r) r F ≤
          C * cubeOscillation (cube x (l + b)) (l + b) F) ∧
        affineExcessScaled l (cube x l) F ≤
          C * (ϑ ^ b + η) * cubeOscillation (cube x (l + b)) (l + b) F := by
  set K : ℝ := (3 : ℝ) ^ (1 + (d : ℝ) / 2) with hK
  obtain ⟨A, hA, H⟩ := exists_iterSeq_homogeneous.{0} k hk ϑ h0 h1 K (14 * K)
  refine ⟨30 * A, by linarith, ?_⟩
  intro x l b F hF c ξ hmin η hη hsmall hstep
  have hlb : l ≤ l + b := by lia
  have hsub {r : ℤ} (hr : r ≤ l + b) : MemLp F 2 (volume.restrict (cube x r)) :=
    hF.mono_measure (Measure.restrict_mono (TwoLevel.chainA_cube_subset x hr) le_rfl)
  have hfac (r : ℤ) : (3 : ℝ) ^ (r - (r - 1)) *
      Real.sqrt ((volume (cube x r)).toReal / (volume (cube x (r - 1))).toReal) = K := by
    rw [TwoLevel.three_zpow_mul_sqrt_volume_cube, hK]
    congr 1
    push_cast
    ring
  have hE (r : ℤ) : 0 ≤ affineExcessScaled r (cube x r) F :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
  have hM (r : ℤ) : 0 ≤ cubeOscillation (cube x r) r F :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hsmall' : A * (b * η) ≤ 1 := by
    have : 0 ≤ A * (b * η) := by positivity
    linarith only [this, hsmall]
  have h := H (V := EuclideanSpace ℝ (Fin d)) l b (fun r ↦ affineExcessScaled r (cube x r) F)
    (fun r ↦ WithLp.toLp 2 (ξ r)) η hη hsmall' (fun r _ ↦ hE r) (fun r hr ↦ ?_) (fun r hr ↦ ?_) hstep
  · -- (e.dm.pyth) on the largest cube bounds `S` by `15 M`, and on `x + □_r` it bounds `M`
    obtain ⟨hall, hlast⟩ := h
    change ∀ r ∈ _, vecNorm (ξ r) + _ ≤ A * (vecNorm (ξ (l + b)) + _) at hall
    change _ ≤ A * (ϑ ^ b + η) * (vecNorm (ξ (l + b)) + _) at hlast
    have htop := (TwoLevel.two_pyth (TwoLevel.isBox_cube x (l + b)) hF
      (hmin _ (Finset.mem_Icc.2 ⟨hlb, le_rfl⟩))).1
    rw [← vecNorm_sq_eq_vecNormSq] at htop
    have hS : vecNorm (ξ (l + b)) + affineExcessScaled (l + b) (cube x (l + b)) F ≤
        15 * cubeOscillation (cube x (l + b)) (l + b) F := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (hM _))
      nlinarith only [htop, sq_nonneg (vecNorm (ξ (l + b)) -
        192 * affineExcessScaled (l + b) (cube x (l + b)) F), sq_nonneg (vecNorm (ξ (l + b)))]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · have hp := (TwoLevel.two_pyth (TwoLevel.isBox_cube x r) (hsub (Finset.mem_Icc.1 hr).2)
        (hmin r hr)).2
      rw [← vecNorm_sq_eq_vecNormSq] at hp
      have hMr : cubeOscillation (cube x r) r F ≤
          vecNorm (ξ r) + affineExcessScaled r (cube x r) F := by
        refine le_of_sq_le_sq ?_ (add_nonneg (vecNorm_nonneg _) (hE r))
        nlinarith only [hp, mul_nonneg (vecNorm_nonneg (ξ r)) (hE r), sq_nonneg (vecNorm (ξ r))]
      have h2 := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ A)
      linarith only [hall r hr, hMr, h2, hE r]
    · refine hlast.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_)
      have : 0 ≤ A * (ϑ ^ b + η) * cubeOscillation (cube x (l + b)) (l + b) F :=
        mul_nonneg (by positivity) (hM _)
      linarith only [this]
  · obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.1 hr
    have h2 := TwoLevel.vecNorm_slope_sub_le_of_subset_box (TwoLevel.isBox_cube x r)
      (TwoLevel.isBox_cube x (r - 1)) (TwoLevel.chainA_cube_subset x (by lia)) (hsub hr2)
      (hmin r (Finset.mem_Icc.2 ⟨hr1.le, hr2⟩)) (hmin (r - 1) (Finset.mem_Icc.2 ⟨by lia, by lia⟩))
    rw [hfac, ← mul_assoc] at h2
    exact h2
  · obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.1 hr
    have h2 := TwoLevel.excess_le_of_subset_box (TwoLevel.isBox_cube x r)
      (TwoLevel.isBox_cube x (r - 1)) (TwoLevel.chainA_cube_subset x (by lia)) (hsub hr2)
    rwa [hfac] at h2

end ScalarMultifractal.Dimension.Local
