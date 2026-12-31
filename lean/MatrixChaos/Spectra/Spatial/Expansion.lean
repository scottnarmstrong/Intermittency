module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Spectra.Spatial.Minors
import MatrixChaos.Spectra.Spatial.Frame
import MatrixChaos.Lengths.Law.Frames

/-! # Deterministic form of the spatial comparison

`G` and `G'` are the products of the bands `B` and `B'` at two points, with the same orthogonal
start. If the QR logs of `G` stay within `τ` of `i z`, the bands at the first point have norm at
most `e^τ` and `|B'_i - B_i| ≤ D e^{i - t + τ}`, then, if `n e^{-τ}` and `e^{n - t + K τ}` are
small, the norm of `G'_n` is at most `C e^{n S*_1(z) + K τ}`. If also `S*_m(z) - S_m(z) ≤ 1`, the
volumes `e^{S'}` and `e^{S}`, `S'` and `S` the `m`-th prefix sums of the QR logs of `G'_n` and
`G_n`, satisfy `|e^{S'} - e^{S}| ≤ C n e^{n - t + K τ} e^{S}` (Lemma 12.7,
`12-spectra.tex:121-125`). -/

public section

open Matrix Finset

namespace MatrixChaos

variable {d m : ℕ}

/-- The sum of the `m` largest coordinates of a sum-zero vector is nonnegative: average over the
cyclic shifts of `m` consecutive coordinates. -/
private theorem topSum_nonneg (hd : 2 ≤ d) (hm : m ≤ d) {z : Fin d → ℝ} (hz : z ∈ sumZero d) :
    0 ≤ topSum m hm z := by
  have : NeZero d := ⟨by omega⟩
  have h : ∑ c : Fin d, ∑ r : Fin m, z (c + Fin.castLE hm r) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun r _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (Fin.castLE hm r)) _ z fun _ => rfl).trans hz
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le (s := univ) (f := fun _ : Fin d => (0 : ℝ))
    (g := fun c => ∑ r : Fin m, z (c + Fin.castLE hm r)) univ_nonempty (by simp [h])
  exact hc.trans (spatial_sum_le_topSum hm z
    ((add_right_injective c).comp (Fin.castLE_injective hm)))

/-- The volume of the first columns, read in any orthogonal frame, is `e^{S_m(L)}`. -/
private theorem wedgeNorm_frame_eq (hm : m ≤ d) {G O : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.det ≠ 0) (hO : O ∈ orthogonalGroup (Fin d) ℝ) :
    wedgeNorm ((Oᵀ * G).submatrix id (Fin.castLE hm)).col =
      Real.exp (prefixSum m hm (qrLog G hG)) := by
  let e (i : Fin m) : Fin d → ℝ := Pi.single (Fin.castLE hm i) 1
  have he (i j : Fin m) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    simp [e, dotProduct, Pi.single_apply, (Fin.castLE_injective hm).eq_iff, eq_comm]
  have hpos : 0 < wedgeNorm (fun i => G.col (Fin.castLE hm i)) := by
    simpa only [e, mulVec_single_one] using
      Lengths.wedgeNorm_mulVec_pos (isUnit_iff_ne_zero.mpr hG) he
  rw [prefixSum_qrLog_eq_log_wedgeNorm, Real.exp_log hpos]
  exact Lengths.wedgeNorm_orthogonal_mulVec (fun i => G.col (Fin.castLE hm i))
    (transpose_mem_unitaryGroup_iff.mpr hO)

/-- Bounds for the product of the diagonal scalings over the rows of a minor. -/
private theorem prod_scale_bounds {τ κ : ℝ} (hκ : 0 ≤ κ) {w : Fin d → ℝ}
    (hw : ∀ k, |w k| ≤ τ) (J : Fin m → Fin d) :
    Real.exp (-(m * τ)) ≤ ∏ r, Real.exp (w (J r) + κ * (J r : ℕ)) ∧
      ∏ r, Real.exp (w (J r) + κ * (J r : ℕ)) ≤ Real.exp (m * (τ + κ * d)) := by
  rw [← Real.exp_sum]
  constructor <;> refine Real.exp_le_exp.mpr ?_
  · calc -(m * τ) = ∑ _r : Fin m, -τ := by simp
      _ ≤ _ := sum_le_sum fun r _ => by
        have : 0 ≤ κ * ((J r : ℕ) : ℝ) := by positivity
        linarith [(abs_le.mp (hw (J r))).1]
  · calc _ ≤ ∑ _r : Fin m, (τ + κ * d) := sum_le_sum fun r _ => by
          have hk : ((J r : ℕ) : ℝ) ≤ d := by exact_mod_cast (J r).isLt.le
          have := mul_le_mul_of_nonneg_left hk hκ
          linarith [(abs_le.mp (hw (J r))).2]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

section Data

variable {n : ℕ} {G G' B B' : ℕ → Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ} {τ t D : ℝ}
  (hG : ∀ i, (G i).det ≠ 0)

/-- The matrix `G'_i` in the QR frame of `G_i`, rescaled, restricted to the columns `c`. -/
private noncomputable def scaled (z : Fin d → ℝ) (κ : ℝ) (G' : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin m → Fin d) (i : ℕ) : Matrix (Fin d) (Fin m) ℝ :=
  diagonal (fun k => Real.exp ((i * z k - qrLog (G i) (hG i) k) + κ * k)) *
    ((qrFrame (G i) (hG i))ᵀ * G' i).submatrix id c

/-- The rescaled band number `i`. -/
private noncomputable def scaledStep (z : Fin d → ℝ) (κ : ℝ) (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (i : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  spatialStep κ (fun k => (i + 1 : ℕ) * z k - qrLog (G (i + 1)) (hG (i + 1)) k)
    (fun k => i * z k - qrLog (G i) (hG i) k) (qrFrame (G (i + 1)) (hG (i + 1)))
    (qrFrame (G i) (hG i)) (B i)

private theorem scaled_succ (κ : ℝ) {i : ℕ} (h : G' (i + 1) = B i * G' i) (c : Fin m → Fin d) :
    scaled hG z κ G' c (i + 1) = scaledStep hG z κ B i * scaled hG z κ G' c i :=
  spatialStep_mul κ _ _ (qrFrame_mem_orthogonalGroup (G i) (hG i)) h c

/-- The rescaled bands at the two points are `diag(e^{z_k})` up to small entries, and differ by
`O(e^{i - t})`. -/
private theorem scaledStep_facts (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hstep : ∀ i < n, G (i + 1) = B i * G i)
    (hL : ∀ i ≤ n, ∀ k, |qrLog (G i) (hG i) k - i * z k| ≤ τ)
    (hB : ∀ i < n, matrixOpNorm (B i) ≤ Real.exp τ)
    (hBB : ∀ i < n, matrixOpNorm (B' i - B i) ≤ D * Real.exp (i - t + τ))
    {K : ℝ} (hK : 3 ≤ K) (hsmall : D * Real.exp (n - t + (K * d + K) * τ) ≤ 1)
    {i : ℕ} (hi : i < n) :
    (∀ k l, |scaledStep hG z (K * τ) B i k l| ≤ 3 * Real.exp (3 * τ)) ∧
    (∀ k l, |scaledStep hG z (K * τ) B' i k l| ≤ 3 * Real.exp (3 * τ)) ∧
    (∀ k l, |scaledStep hG z (K * τ) B' i k l - diagonal (fun j => Real.exp (z j)) k l| ≤
      2 * Real.exp ((3 - K) * τ)) ∧
    (∀ k l, |scaledStep hG z (K * τ) B' i k l - scaledStep hG z (K * τ) B i k l| ≤
      D * Real.exp ((3 + K * d) * τ + i - t)) ∧
    ∀ k, Real.exp (z k) ≤ Real.exp (3 * τ) := by
  have hκ : 0 ≤ K * τ := by positivity
  have hw (i : ℕ) (hi : i ≤ n) (k : Fin d) : |(i : ℝ) * z k - qrLog (G i) (hG i) k| ≤ τ := by
    rw [abs_sub_comm]
    exact hL i hi k
  obtain ⟨h₁, hz⟩ := spatialStep_near_diagonal (z := z) hκ (hG i) (hG (i + 1)) (hstep i hi)
    (hw (i + 1) hi) (hw i hi.le) (fun k => by push_cast; ring) (hB i hi)
  rw [show 3 * τ - K * τ = (3 - K) * τ by ring] at h₁
  have h₂ (k l : Fin d) : |scaledStep hG z (K * τ) B' i k l - scaledStep hG z (K * τ) B i k l| ≤
      D * Real.exp ((3 + K * d) * τ + i - t) := by
    rw [← Matrix.sub_apply, scaledStep, scaledStep, spatialStep_sub]
    refine (abs_spatialStep_le_of_nonneg hκ (qrFrame_mem_orthogonalGroup _ (hG (i + 1)))
      (qrFrame_mem_orthogonalGroup _ (hG i)) (hw (i + 1) hi) (hw i hi.le) _ k l).trans ?_
    refine (mul_le_mul_of_nonneg_left (hBB i hi) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have h₃ : D * Real.exp ((3 + K * d) * τ + i - t) ≤ Real.exp ((3 - K) * τ) := by
    have hin : (i : ℝ) ≤ n := by exact_mod_cast hi.le
    calc _ ≤ D * Real.exp (n - t + (K * d + K) * τ + (3 - K) * τ) := by
          gcongr
          linarith
      _ = D * Real.exp (n - t + (K * d + K) * τ) * Real.exp ((3 - K) * τ) := by
          rw [Real.exp_add _ ((3 - K) * τ), mul_assoc]
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hsmall
  have h₄ : Real.exp ((3 - K) * τ) ≤ Real.exp (3 * τ) := by
    gcongr
    linarith
  have hN (k l : Fin d) : |diagonal (fun j => Real.exp (z j)) k l| ≤ Real.exp (3 * τ) := by
    rw [diagonal_apply]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      exact hz k
    · simpa using (Real.exp_pos _).le
  have h₁' (k l : Fin d) : |scaledStep hG z (K * τ) B i k l -
      diagonal (fun j => Real.exp (z j)) k l| ≤ Real.exp ((3 - K) * τ) := h₁ k l
  have h₅ (k l : Fin d) : |scaledStep hG z (K * τ) B' i k l -
      diagonal (fun j => Real.exp (z j)) k l| ≤ 2 * Real.exp ((3 - K) * τ) := by
    have := abs_sub_le (scaledStep hG z (K * τ) B' i k l) (scaledStep hG z (K * τ) B i k l)
      (diagonal (fun j => Real.exp (z j)) k l)
    linarith [h₂ k l, h₁' k l]
  refine ⟨fun k l => ?_, fun k l => ?_, h₅, h₂, hz⟩
  · have := abs_sub_abs_le_abs_sub (scaledStep hG z (K * τ) B i k l)
      (diagonal (fun j => Real.exp (z j)) k l)
    linarith [h₁' k l, hN k l, Real.exp_pos (3 * τ)]
  · have := abs_sub_abs_le_abs_sub (scaledStep hG z (K * τ) B' i k l)
      (diagonal (fun j => Real.exp (z j)) k l)
    linarith [h₅ k l, hN k l]

/-- The growth factor of one rescaled band is `e^{S*_m(z)} (1 + C e^{-τ})`. -/
private theorem growth_factor_le (hm : m ≤ d) (hS : 0 ≤ topSum m hm z) :
    Real.exp (topSum m hm z) + (d : ℝ) ^ m *
      (m * (3 * Real.exp (3 * τ)) ^ m * (2 * Real.exp ((3 - (3 * m + 4)) * τ))) ≤
    (1 + (d : ℝ) ^ m * m * 3 ^ m * 2 * Real.exp (-τ)) * Real.exp (topSum m hm z) := by
  have he : (Real.exp (3 * τ)) ^ m * Real.exp ((3 - (3 * m + 4)) * τ) = Real.exp (-τ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  calc _ = Real.exp (topSum m hm z) + (d : ℝ) ^ m * m * 3 ^ m * 2 *
        ((Real.exp (3 * τ)) ^ m * Real.exp ((3 - (3 * m + 4)) * τ)) * 1 := by ring
    _ ≤ Real.exp (topSum m hm z) + (d : ℝ) ^ m * m * 3 ^ m * 2 * Real.exp (-τ) *
        Real.exp (topSum m hm z) := by
      rw [he]
      gcongr
      exact Real.one_le_exp hS
    _ = _ := by ring

private theorem one_add_pow_le {C : ℝ} (hC : 0 ≤ C) (h : C * n * Real.exp (-τ) ≤ 1) :
    (1 + C * Real.exp (-τ)) ^ n ≤ Real.exp 1 := by
  calc _ ≤ Real.exp (C * Real.exp (-τ)) ^ n := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp (C * n * Real.exp (-τ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr h

private theorem scaled_minor (κ : ℝ) (c : Fin m → Fin d) (i : ℕ) (J : Fin m → Fin d) :
    ((scaled hG z κ G' c i).submatrix J id).det =
      (∏ r, Real.exp ((i * z (J r) - qrLog (G i) (hG i) (J r)) + κ * (J r : ℕ))) *
        ((((qrFrame (G i) (hG i))ᵀ * G' i).submatrix id c).submatrix J id).det :=
  spatial_minor_diagonal_mul _ _ J

end Data

/-- Deterministic form of Lemma 12.7(i): the norm of the product of the bands at the second
point. -/
theorem spatial_product_norm_le (hd : 2 ≤ d) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (G G' B B' : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (hG : ∀ i, (G i).det ≠ 0) (z : Fin d → ℝ) (τ t : ℝ), 0 < n → z ∈ sumZero d → 0 ≤ τ →
      G 0 = G' 0 → G 0 ∈ orthogonalGroup (Fin d) ℝ →
      (∀ i < n, G (i + 1) = B i * G i) → (∀ i < n, G' (i + 1) = B' i * G' i) →
      (∀ i ≤ n, ∀ k, |qrLog (G i) (hG i) k - i * z k| ≤ τ) →
      (∀ i < n, matrixOpNorm (B i) ≤ Real.exp τ) →
      (∀ i < n, matrixOpNorm (B' i - B i) ≤ D * Real.exp (i - t + τ)) →
      C * n * Real.exp (-τ) ≤ 1 → C * Real.exp (n - t + K * τ) ≤ 1 →
      matrixOpNorm (G' n) ≤ C * Real.exp (n * topSum 1 (by omega) z + K * τ) := by
  obtain ⟨C₀, hC₀, hop⟩ := spatial_exists_matrixOpNorm_le d
  have hd1 : 1 ≤ d := by omega
  refine ⟨D + (d : ℝ) ^ 1 * (1 : ℕ) * 3 ^ 1 * 2 + C₀ * Real.exp 1, 7 * d + 7, by positivity,
    by positivity, ?_⟩
  intro n G G' B B' hG z τ t hn0 hz hτ h0 h0o hstep hstep' hL hB hBB hs₁ hs₂
  have hS := topSum_nonneg hd hd1 hz
  set C₁ : ℝ := (d : ℝ) ^ 1 * (1 : ℕ) * 3 ^ 1 * 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hsmall : D * Real.exp (n - t + (7 * d + 7) * τ) ≤ 1 := by
    refine le_trans ?_ hs₂
    gcongr
    linarith [mul_pos hC₀ (Real.exp_pos 1)]
  have hn : C₁ * n * Real.exp (-τ) ≤ 1 := by
    refine le_trans ?_ hs₁
    gcongr
    linarith [mul_pos hC₀ (Real.exp_pos 1)]
  have hf (i : ℕ) (hi : i < n) := scaledStep_facts hG hτ hD hstep hL hB hBB
    (K := 7) (by norm_num) hsmall hi
  have hO (i : ℕ) : (qrFrame (G i) (hG i))ᵀ ∈ orthogonalGroup (Fin d) ℝ :=
    transpose_mem_unitaryGroup_iff.mpr (qrFrame_mem_orthogonalGroup _ (hG i))
  have hw (i : ℕ) (hi : i ≤ n) (k : Fin d) : |(i : ℝ) * z k - qrLog (G i) (hG i) k| ≤ τ := by
    rw [abs_sub_comm]
    exact hL i hi k
  have hκ : 0 ≤ 7 * τ := by positivity
  have hzero (k l : Fin d) : |((qrFrame (G 0) (hG 0))ᵀ * G' 0) k l| ≤ 1 := by
    refine (qr_abs_entry_le_matrixOpNorm _ k l).trans ?_
    have h := qr_matrixOpNorm_orthogonal_mul_mul 1 (hO 0) (h0 ▸ h0o : G' 0 ∈ _)
    rw [Matrix.mul_one] at h
    rw [h, matrixOpNorm, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hentry (k l : Fin d) : |((qrFrame (G n) (hG n))ᵀ * G' n) k l| ≤
      Real.exp 1 * Real.exp (n * topSum 1 hd1 z + (7 * d + 7) * τ) := by
    have h₀ (J : Fin 1 → Fin d) :
        |((scaled hG z (7 * τ) G' (fun _ => l) 0).submatrix J id).det| ≤
          Real.exp ((1 : ℕ) * (τ + 7 * τ * d)) := by
      rw [scaled_minor, abs_mul, abs_of_pos (prod_pos fun _ _ => Real.exp_pos _)]
      refine (mul_le_of_le_one_right (prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_).trans
        (prod_scale_bounds hκ (hw 0 n.zero_le) J).2
      rw [det_unique]
      exact hzero _ _
    have hgrow := spatial_minor_growth hd1 (n := n) (V := scaled hG z (7 * τ) G' fun _ => l)
      (M := scaledStep hG z (7 * τ) B') (z := z) (a := 3 * Real.exp (3 * τ))
      (s := 2 * Real.exp ((3 - (3 * (1 : ℕ) + 4)) * τ))
      (by linarith [Real.one_le_exp (show 0 ≤ 3 * τ by positivity)])
      (fun i hi => scaled_succ hG _ (hstep' i hi) _) (fun i hi => (hf i hi).2.1)
      ?_ ?_ (by positivity) h₀ fun _ => k
    · have hfac := growth_factor_le (τ := τ) hd1 hS
      have hlow := (prod_scale_bounds hκ (hw n le_rfl) fun _ : Fin 1 => k).1
      rw [scaled_minor, abs_mul, abs_of_pos (prod_pos fun _ _ => Real.exp_pos _), det_unique]
        at hgrow
      change _ * |((qrFrame (G n) (hG n))ᵀ * G' n) k l| ≤ _ at hgrow
      have h₁ := (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans (hgrow.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfac n)
          (Real.exp_pos _).le))
      rw [mul_pow, ← Real.exp_nat_mul] at h₁
      have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (one_add_pow_le hC₁0 hn) (Real.exp_pos _).le) (Real.exp_pos _).le)
      have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos τ).le
      rw [← mul_assoc, ← Real.exp_add, Nat.cast_one, one_mul, add_neg_cancel, Real.exp_zero,
        one_mul] at h₃
      refine h₃.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    · exact fun _ k => ((hf 0 hn0).2.2.2.2 k).trans (by linarith [Real.exp_pos (3 * τ)])
    · intro i hi k l
      refine ((hf i hi).2.2.1 k l).trans_eq ?_
      norm_num
  have hE : matrixOpNorm (G' n) = matrixOpNorm ((qrFrame (G n) (hG n))ᵀ * G' n) := by
    rw [← qr_matrixOpNorm_orthogonal_mul_mul (G' n) (hO n) (one_mem _), Matrix.mul_one]
  rw [hE]
  refine (hop _ _ (by positivity) hentry).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith

/-- Deterministic form of Lemma 12.7(ii): the volume of the first `m` columns of the product of
the bands at the second point. -/
theorem spatial_product_prefixSum_sub_le (hd : 2 ≤ d) (hm : m ≤ d) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (G G' B B' : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (hG : ∀ i, (G i).det ≠ 0) (hG' : ∀ i, (G' i).det ≠ 0) (z : Fin d → ℝ) (τ t : ℝ),
      0 < n → z ∈ sumZero d → 0 ≤ τ → G 0 = G' 0 →
      (∀ i < n, G (i + 1) = B i * G i) → (∀ i < n, G' (i + 1) = B' i * G' i) →
      (∀ i ≤ n, ∀ k, |qrLog (G i) (hG i) k - i * z k| ≤ τ) →
      (∀ i < n, matrixOpNorm (B i) ≤ Real.exp τ) →
      (∀ i < n, matrixOpNorm (B' i - B i) ≤ D * Real.exp (i - t + τ)) →
      topSum m hm z - prefixSum m hm z ≤ 1 →
      C * n * Real.exp (-τ) ≤ 1 → C * Real.exp (n - t + K * τ) ≤ 1 →
      |Real.exp (prefixSum m hm (qrLog (G' n) (hG' n))) -
          Real.exp (prefixSum m hm (qrLog (G n) (hG n)))| ≤
        C * n * Real.exp (n - t + K * τ) * Real.exp (prefixSum m hm (qrLog (G n) (hG n))) := by
  let κ : ℝ := 3 * m + 4
  let C₁ : ℝ := (d : ℝ) ^ m * m * 3 ^ m * 2
  let C₂ : ℝ := (d : ℝ) ^ m * m * 3 ^ m * D * Real.sqrt m.factorial
  let K₂ : ℝ := 3 * m + 3 + κ * d + m * (1 + κ * d) + m
  let C₃ : ℝ := Real.sqrt ((d : ℝ) ^ m) * Real.exp 1 * C₂
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨D + C₁ + C₃ + 1, κ * d + κ + K₂ + 2 * m, by positivity, by positivity, ?_⟩
  intro n G G' B B' hG hG' z τ t hn0 hz hτ h0 hstep hstep' hL hB hBB htop hs₁ hs₂
  have hS := topSum_nonneg hd hm hz
  have hsmall : D * Real.exp (n - t + (κ * d + κ) * τ) ≤ 1 := by
    refine le_trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (by positivity)) hs₂
    have : 0 ≤ (K₂ + 2 * m) * τ := by positivity
    linarith
  have hn : C₁ * n * Real.exp (-τ) ≤ 1 := by
    refine le_trans ?_ hs₁
    gcongr
    linarith
  have hf (i : ℕ) (hi : i < n) := scaledStep_facts hG hτ hD hstep hL hB hBB
    (K := κ) (by linarith [show (0 : ℝ) ≤ m from m.cast_nonneg, show κ = 3 * m + 4 from rfl])
    hsmall hi
  have hO (i : ℕ) := qrFrame_mem_orthogonalGroup _ (hG i)
  have hw (i : ℕ) (hi : i ≤ n) (k : Fin d) : |(i : ℝ) * z k - qrLog (G i) (hG i) k| ≤ τ := by
    rw [abs_sub_comm]
    exact hL i hi k
  have hκτ : 0 ≤ κ * τ := by positivity
  have hpre (i : ℕ) (hi : i ≤ n) :
      |prefixSum m hm (qrLog (G i) (hG i)) - i * prefixSum m hm z| ≤ m * τ := by
    rw [← sum_castLE_eq_prefixSum, ← sum_castLE_eq_prefixSum, mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hL i hi _).trans_eq (by simp))
  -- the minors at the first point
  have hfirst (i : ℕ) (hi : i < n) (J : Fin m → Fin d) :
      |((scaled hG z (κ * τ) G (Fin.castLE hm) i).submatrix J id).det| ≤
        Real.sqrt m.factorial *
          Real.exp (m * (τ + κ * τ * d) + m * τ + i * prefixSum m hm z) := by
    rw [scaled_minor, abs_mul, abs_of_pos (prod_pos fun _ _ => Real.exp_pos _)]
    have h := spatial_abs_minor_le
      (((qrFrame (G i) (hG i))ᵀ * G i).submatrix id (Fin.castLE hm)) J
    rw [wedgeNorm_frame_eq hm (hG i) (hO i)] at h
    refine (mul_le_mul (prod_scale_bounds hκτ (hw i hi.le) J).2 h (abs_nonneg _)
      (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    linarith [(abs_le.mp (hpre i hi.le)).2]
  -- the expansion
  have hdiff (J : Fin m → Fin d) := spatial_minor_sub_le hm (n := n)
    (V := scaled hG z (κ * τ) G (Fin.castLE hm)) (V' := scaled hG z (κ * τ) G' (Fin.castLE hm))
    (M := scaledStep hG z (κ * τ) B) (M' := scaledStep hG z (κ * τ) B') (z := z)
    (a := 3 * Real.exp (3 * τ)) (s := 2 * Real.exp ((3 - κ) * τ)) (q := 1 + C₁ * Real.exp (-τ))
    (E := Real.exp (prefixSum m hm z + 1)) (R := C₂ * Real.exp (K₂ * τ - t))
    (ρ := fun i => D * Real.exp ((3 + κ * d) * τ + i - t))
    (f := fun i => Real.sqrt m.factorial *
      Real.exp (m * (τ + κ * τ * d) + m * τ + i * prefixSum m hm z))
    (by linarith [Real.one_le_exp (show 0 ≤ 3 * τ by positivity)])
    (fun i hi => scaled_succ hG _ (hstep i hi) _) (fun i hi => scaled_succ hG _ (hstep' i hi) _)
    (by simp only [scaled]; rw [← h0]) (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2.1)
    (fun _ k => ((hf 0 hn0).2.2.2.2 k).trans (by linarith [Real.exp_pos (3 * τ)]))
    (fun i hi => (hf i hi).2.2.1) (fun i hi => (hf i hi).2.2.2.1) hfirst
    (by linarith [mul_nonneg hC₁ (Real.exp_pos (-τ)).le]) (Real.one_le_exp (by linarith))
    (by positivity)
    ((growth_factor_le hm hS).trans (by
      gcongr
      linarith))
    (fun i _ => le_of_eq (by
      have he : Real.exp (3 * τ) ^ m * Real.exp ((3 + κ * d) * τ + i - t) *
          Real.exp (m * (τ + κ * τ * d) + m * τ + i * prefixSum m hm z) =
          Real.exp (K₂ * τ - t) * Real.exp (prefixSum m hm z + 1) ^ i := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        simp only [K₂]
        ring_nf
      rw [mul_assoc C₂, ← he]
      simp only [C₂]
      ring)) J
  have hminor (J : Fin m → Fin d) :
      |((((qrFrame (G n) (hG n))ᵀ * G' n).submatrix id (Fin.castLE hm)).submatrix J id).det -
        ((((qrFrame (G n) (hG n))ᵀ * G n).submatrix id (Fin.castLE hm)).submatrix J id).det| ≤
      Real.exp (m * τ) * (n * (Real.exp 1 * Real.exp (n * (prefixSum m hm z + 1))) *
        (C₂ * Real.exp (K₂ * τ - t))) := by
    have h := hdiff J
    rw [scaled_minor, scaled_minor, ← mul_sub, abs_mul,
      abs_of_pos (prod_pos fun _ _ => Real.exp_pos _), mul_pow, ← Real.exp_nat_mul] at h
    have h₁ := (mul_le_mul_of_nonneg_right (prod_scale_bounds hκτ (hw n le_rfl) J).1
      (abs_nonneg _)).trans h
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
    refine h₁.trans ?_
    gcongr
    exact one_add_pow_le hC₁ hn
  have hwedge := spatial_wedgeNorm_sub_le (by positivity) hminor
  rw [wedgeNorm_frame_eq hm (hG' n) (hO n), wedgeNorm_frame_eq hm (hG n) (hO n)] at hwedge
  refine hwedge.trans ?_
  calc _ = C₃ * n * Real.exp (m * τ + n * (prefixSum m hm z + 1) + (K₂ * τ - t)) := by
        rw [Real.exp_add, Real.exp_add]
        simp only [C₃]
        ring
    _ ≤ C₃ * n * Real.exp (n - t + (κ * d + κ + K₂ + 2 * m) * τ +
        prefixSum m hm (qrLog (G n) (hG n))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : 0 ≤ (κ * d + κ) * τ := by positivity
      linarith [(abs_le.mp (hpre n le_rfl)).1]
    _ ≤ _ := by
      rw [Real.exp_add _ (prefixSum m hm _), ← mul_assoc]
      gcongr
      linarith

end MatrixChaos
