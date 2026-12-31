module

public import AnomalousScaling.Prelim.Defs.Error
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Variables
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde
public import QuenchedIntermittency.Separation.Background.Errors.Good
public import QuenchedIntermittency.Separation.Background.Prob.Weights
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Summation
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.ShellShift
import QuenchedIntermittency.Separation.Background.Errors.Elliptic

/-! # The errors on the good event

Section 11, Step 6d (`12-order.tex:315–320`), centred at `0`. For a sample with `Y_i ≤ T/w_i` for all
`i ≤ m + D_*`:

* (e.ord6.fine): `ℰ_{1/64}(□_r; a_b, σ̄_b) ≤ C (√(T ε) + T² 3^{-9 ς D}) √γ` if `b + L + D ≤ r`,
  `n ≤ r ≤ m`, where `L` is the cutoff of the variable `Y` and `D = L_hom - L_cut`;
* `ℰ_{1/128}(□_r; a_m - (k_m - k_r)_{□_r}, σ̄_r) ≤ C T² √γ` for `n ≤ r ≤ m`;
* `ℰ_{1/128}(□_r; a_b, σ̄_b) ≤ C T² √γ` for `b ≤ r ≤ b + 6`, and the same for the index `1/32` on
  the cubes, not necessarily triadic, inside `□_r`.

The constants depend only on `d` and `c*`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

/-- On the good event the variable of Lemma 10.1 is bounded. -/
theorem qibYBound_of_tiltY_le {M : ABKModel d} {ε : ℝ} {L n i : ℤ} {T : ℝ} {ω : ℤ → ShellField d}
    (h : tiltY M ε L ω i ≤ ENNReal.ofReal (T / qibWeight n i)) : QibYBound M ω T n i := by
  refine (le_trans (le_add_right le_self_add) h).trans_eq ?_
  rw [qibWeight, Real.rpow_neg (by norm_num), div_inv_eq_mul]

omit [NeZero d] in
/-- The response below a cutoff, from the bound of its column. -/
private theorem coarseJ_le_of_column {M : ABKModel d} {L n ι j b r : ℤ} {T c : ℝ}
    {ω : ℤ → ShellField d} (hT : 0 ≤ T) (hc : 0 < c)
    (h : annularColumn (cutoffResponse M L) ι ω / ENNReal.ofReal c ≤
      ENNReal.ofReal (T / qibWeight n ι)) (hnr : n ≤ r) (hι : ι ≤ r) (hj : j < ι) {y : Vec d}
    (hy : y ∈ whitneyCentres (qibCd d) ∅ 0 ι j) (hb : b ≤ j - L) :
    coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b) ≤
      T * c * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := by
  have hw := (qibWeight_bounds n ι).1
  have h1 : annularColumn (cutoffResponse M L) ι ω ≤ ENNReal.ofReal (T / qibWeight n ι * c) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.div_le_iff (by simpa using hc) ENNReal.ofReal_ne_top).1 h
  have h2 : ENNReal.ofReal (coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b)) ≤
      cutoffResponse M L j y ω := le_iSup₂_of_le b hb le_rfl
  have h3 := h2.trans ((le_annularColumn (cutoffResponse M L) hj hy ω).trans
    (mul_le_mul_right h1 _))
  rw [← ENNReal.ofReal_mul (by positivity)] at h3
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3).trans ?_
  have hexp : (3 : ℝ) ^ (qibS * ((ι : ℝ) - j)) * (3 : ℝ) ^ (qibS * max ((n : ℝ) - ι) 0 / 2) ≤
      (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hnr' : (n : ℝ) ≤ r := Int.cast_le.2 hnr
    have hι' : (ι : ℝ) ≤ r := Int.cast_le.2 hι
    have hm : (ι : ℝ) - j + max ((n : ℝ) - ι) 0 / 2 ≤ r - j := by
      rcases max_cases ((n : ℝ) - ι) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    have hs : (0 : ℝ) ≤ qibS := by norm_num [qibS]
    linarith only [mul_le_mul_of_nonneg_left hm hs]
  calc _ = T * c * ((3 : ℝ) ^ (qibS * ((ι : ℝ) - j)) *
        (3 : ℝ) ^ (qibS * max ((n : ℝ) - ι) 0 / 2)) := by
        rw [qibWeight, Real.rpow_neg (by norm_num), div_inv_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

private theorem hundred_le_qibCd : 100 ≤ qibCd d := by
  have h1 := qibCd_ge d
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  linarith only [h1, h2]

/-- The Whitney bound on the cube `□_r`, for a field with a bound for its responses. -/
private theorem exists_error_le_of_coarseJ (d : ℕ) [NeZero d] (s e : ℝ) (hs : 0 < s)
    (he : e ≤ 1 / 2) (hes : e < 2 * s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube 0 r) a →
      ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 0 ≤ A →
      (∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j →
        cube y j ⊆ cube 0 r → j + 5 ≤ ι → coarseJ (cube y j) a σ ≤ A * (3 : ℝ) ^ (e * ((r : ℝ) - j))) →
      homogErrorS s 1 0 r a σ ≤ C * Real.sqrt A := by
  obtain ⟨C, hC, h⟩ := pre_count_error_le_of_whitney_s d (qibCd d) hundred_le_qibCd s e hs he hes
  refine ⟨C, hC, fun r a ha σ hσ A hA hJ ↦ ?_⟩
  have h1 := h ∅ 0 r 1 (one_mem _) a (by rwa [pathCentre_empty, compare_rotCube_one]) σ hσ A hA
    fun ι hι j y hy hsub ↦ by
      rw [compare_rotCube_one]
      rw [pathCentre_empty] at hsub
      exact hJ ι hι j y hy hsub (add_five_le_of_mem_whitneyCentres hundred_le_qibCd hy)
  rw [pathCentre_empty] at h1
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans ?_)
  rw [mul_pow, Real.sq_sqrt hA]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) hA

omit [NeZero d] in
private theorem isBounded_cube (y : Vec d) (r : ℤ) : Bornology.IsBounded (cube y r) := by
  rw [← compare_rotCube_one]
  exact (rotCube_isDomain (one_mem _) y r).2.1

/-- The hypotheses on the errors and the shells for the cubes of `□_r`, on the good event. -/
private theorem good_inputs {M : ABKModel d} {T γ : ℝ} (hg : M.gamma = γ) (hT0 : 0 ≤ T)
    (hγp : 0 < γ) {ω : ℤ → ShellField d} {n m r : ℤ}
    (hY : ∀ i ≤ m + qibDs d, QibYBound M ω T n i) (hnr : n ≤ r) (hrm : r ≤ m) :
    (∀ k ≤ m, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k)) ∧
    ∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j →
      homogErrorS qibS 1 y j (coeffField M.nu (j - 2) ω) (sigmaBar M (j - 2)) ^ 2 ≤
        T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := by
  subst hg
  have hD : (0 : ℤ) ≤ qibDs d := by unfold qibDs; positivity
  exact ⟨qibackA_shellBound M ω hT0 hnr hrm hY, fun ι hι j y hy ↦
    qibackA_err_le M ω hT0 hγp hnr hι hundred_le_qibCd hy (hY ι (by lia))⟩

/-- `√(C (T⁴ γ)) = √C T² √γ`. -/
private theorem sqrt_size {C T γ : ℝ} (hC : 1 ≤ C) :
    Real.sqrt (C * (T ^ 4 * γ)) = Real.sqrt C * T ^ 2 * Real.sqrt γ := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show T ^ 4 = (T ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), mul_assoc]

/-- **The errors of the full field and of the cutoff field at its own scale** (`12-order.tex:320`).
On the cube `□_r`, `n ≤ r ≤ m`, the error of index `1/128` of `a_m - (k_m - k_r)_{□_r}` is at most
`C T² √γ`. The same holds for `a_b` if `b ≤ r ≤ b + 6`, when only the cubes with `j ≤ b + 1` occur, and
then also for the index `1/32` on the cubes inside `□_r`, triadic or not. -/
theorem exists_full_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ n m : ℤ, (∀ i ≤ m + qibDs d, QibYBound M ω T n i) → ∀ r : ℤ, n ≤ r → r ≤ m →
        homogErrorS (1 / 128) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤
          C * T ^ 2 * Real.sqrt γ ∧
        ∀ b ≤ r, r ≤ b + 6 →
          homogErrorS (1 / 128) 1 0 r (coeffField M.nu b ω) (sigmaBar M b) ≤
            C * T ^ 2 * Real.sqrt γ ∧
          ∀ (y : Vec d) (k : ℤ), k ≤ r → cube y k ⊆ cube 0 r →
            homogErrorS (1 / 32) 1 y k (coeffField M.nu b ω) (sigmaBar M b) ≤
              C * (3 : ℝ) ^ (1 / 128 * ((r : ℝ) - k)) * T ^ 2 * Real.sqrt γ := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, -, hJ₁⟩ := exists_coarseJ_tilde_le d hd cstar hcstar
  obtain ⟨C₂, γ₂, hC₂, hγ₂, -, hJ₂⟩ := exists_coarseJ_cutoff_le d hd cstar hcstar
  obtain ⟨Cw, hCw, hW⟩ := exists_error_le_of_coarseJ d (1 / 128) (5 / 1024) (by norm_num)
    (by norm_num) (by norm_num)
  set C₃ : ℝ := Cw * Real.sqrt (C₁ + C₂) with hC₃
  have hC₃1 : 1 ≤ C₃ := one_le_mul_of_one_le_of_one_le hCw (Real.one_le_sqrt.2 (by linarith))
  set S : ℝ := Real.sqrt
    (Algsuperdiff.Section4.Provider.ExcessDecay.offGridStabilityConst d (1 / 32) (1 / 128))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨C₃ * (1 + S), min γ₁ γ₂, one_le_mul_of_one_le_of_one_le hC₃1 (by linarith),
    lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ T hT hTγ ω hω n m hY r hnr hrm
  have hg : M.gamma = γ := hM.1
  have hγp : 0 < γ := hg ▸ M.shellPrefix.gamma_pos
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨hZ, hE⟩ := good_inputs hg hT0 hγp hY hnr hrm
  have hle : C₃ * T ^ 2 * Real.sqrt γ ≤ C₃ * (1 + S) * T ^ 2 * Real.sqrt γ := by
    have : C₃ ≤ C₃ * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    gcongr
  -- a bound of the responses with the exponent `5/1024` gives the bound of the error
  have key {a : CoeffField d} (ha : IsUniformlyElliptic (cube 0 r) a) {σ C : ℝ} (hσ : 0 < σ)
      (hC : C ≤ C₁ + C₂) (h : ∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j →
        cube y j ⊆ cube 0 r → j + 5 ≤ ι →
        coarseJ (cube y j) a σ ≤ C * (T ^ 4 * γ * (3 : ℝ) ^ (5 / 1024 * ((r : ℝ) - j)))) :
      homogErrorS (1 / 128) 1 0 r a σ ≤ C₃ * T ^ 2 * Real.sqrt γ := by
    refine (hW r a ha σ hσ ((C₁ + C₂) * (T ^ 4 * γ)) (by positivity)
      fun ι hι j y hy hsub hj ↦ (h ι hι j y hy hsub hj).trans ?_).trans_eq ?_
    · rw [mul_assoc (C₁ + C₂)]
      gcongr
    · rw [sqrt_size (by linarith), hC₃]; ring
  refine ⟨(key (qibTilde_isUniformlyElliptic M.nu_pos hω hrm) (Annealed.sigmaBar M r).2
    (by linarith) fun ι hι j y hy hsub hj ↦ hJ₁ γ M hM (hγ.trans (min_le_left _ _)) T hT hTγ ω hω
      y j r m (by lia) hrm hsub (hE ι hι j y hy) hZ).trans hle, fun b hbr hrb ↦ ?_⟩
  have hσ : 0 < sigmaBar M b := (Annealed.sigmaBar M b).2
  have hell := coeffField_isUniformlyElliptic M.nu_pos b ω (isBounded_cube (0 : Vec d) r)
  have hmain := key hell hσ (by linarith) fun ι hι j y hy hsub hj ↦ hJ₂ γ M hM
    (hγ.trans (min_le_right _ _)) T hT hTγ ω hω y j b r (by lia) hbr (by lia) hsub (hE ι hι j y hy)
      fun k hk ↦ hZ k (by lia)
  refine ⟨hmain.trans hle, fun y k hk hsub ↦ ?_⟩
  have h := compare_homogErrorS_offGrid (y := (0 : Vec d)) (w := y) (k := k) (n := r) hell hσ
    (t := 1 / 32) (u := 1 / 128) (by norm_num) (by norm_num) (by norm_num) hk (by rwa [zero_add])
  rw [zero_add] at h
  refine h.trans ?_
  calc _ ≤ S * ((3 : ℝ) ^ (1 / 128 * ((r : ℝ) - k)) * (C₃ * T ^ 2 * Real.sqrt γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (by positivity)) hS0
    _ = C₃ * S * (3 : ℝ) ^ (1 / 128 * ((r : ℝ) - k)) * T ^ 2 * Real.sqrt γ := by ring
    _ ≤ C₃ * (1 + S) * (3 : ℝ) ^ (1 / 128 * ((r : ℝ) - k)) * T ^ 2 * Real.sqrt γ := by
      gcongr; linarith

/-- The response of `a_b` on the Whitney cubes of `□_r`, for `b + L + D ≤ r`. -/
private theorem exists_fine_coarseJ_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ L : ℤ, 2 ≤ L → ∀ ω : ℤ → ShellField d,
      Cutoff.LowerTailGood ω →
      ∀ n m : ℤ, (∀ i ≤ m + qibDs d, tiltY M ε L ω i ≤ ENNReal.ofReal (T / qibWeight n i)) →
      ∀ b r D : ℤ, n ≤ r → r ≤ m → 0 ≤ D → b + L + D ≤ r →
      ∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j →
        cube y j ⊆ cube 0 r → j + 5 ≤ ι →
        coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b) ≤
          C * (T * ε + T ^ 4 * (3 : ℝ) ^ (-(18 / 1024 * (D : ℝ)))) * γ *
            (3 : ℝ) ^ (23 / 1024 * ((r : ℝ) - j)) := by
  obtain ⟨C₁, γ₀, hC₁, hγ₀, -, hJ⟩ := exists_coarseJ_cutoff_le d hd cstar hcstar
  refine ⟨C₁, γ₀, hC₁, hγ₀, ?_⟩
  intro γ M hM hγ T hT hTγ ε hε L hL ω hω n m hY b r D hnr hrm hD hbr ι hι j y hy hsub hj
  have hg : M.gamma = γ := hM.1
  have hγp : 0 < γ := hg ▸ M.shellPrefix.gamma_pos
  have hT0 : 0 ≤ T := by linarith
  have hDs : (0 : ℤ) ≤ qibDs d := by unfold qibDs; positivity
  have hYι := hY ι (by lia)
  have hg0 : (0 : ℝ) ≤ (r : ℝ) - j := sub_nonneg.2 (Int.cast_le.2 (by lia))
  set p : ℝ := (3 : ℝ) ^ (23 / 1024 * ((r : ℝ) - j)) with hp
  set q : ℝ := (3 : ℝ) ^ (-(18 / 1024 * (D : ℝ))) with hq
  have hT4 : T ≤ T ^ 4 := le_self_pow₀ hT (by norm_num)
  have hTε : 0 ≤ T * ε := by positivity
  have hTq : 0 ≤ T ^ 4 * q := by positivity
  -- the exponents
  have hexp1 : (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) ≤ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [qibS]; linarith)
  have hexp2 {e : ℝ} (he : e ≤ 5 / 1024) (hjD : j + D ≤ r) :
      (3 : ℝ) ^ (e * ((r : ℝ) - j)) ≤ q * p := by
    rw [hq, hp, ← Real.rpow_add (by norm_num)]
    have h1 : (D : ℝ) ≤ (r : ℝ) - j := by
      have : ((j + D : ℤ) : ℝ) ≤ r := Int.cast_le.2 hjD
      push_cast at this; linarith
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_right he hg0, h1])
  rcases le_or_gt (b + L) j with h1 | h1
  · -- the responses below the cutoff `L`
    have h2 : annularColumn (cutoffResponse M L) ι ω / ENNReal.ofReal (ε * M.gamma) ≤
        ENNReal.ofReal (T / qibWeight n ι) := le_trans le_add_self hYι
    have h3 := coarseJ_le_of_column hT0 (by rw [hg]; positivity) h2 hnr hι (by lia) hy
      (b := b) (by lia)
    rw [hg] at h3
    calc _ ≤ T * (ε * γ) * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := h3
      _ ≤ T * (ε * γ) * p := by gcongr
      _ = 1 * (T * ε) * γ * p := by ring
      _ ≤ C₁ * (T * ε + T ^ 4 * q) * γ * p := by gcongr; linarith
  rcases le_or_gt (b + 2) j with h2 | h2
  · -- the responses between the two cutoffs
    have h3 : annularColumn (cutoffResponse M 2) ι ω / ENNReal.ofReal M.gamma ≤
        ENNReal.ofReal (T / qibWeight n ι) :=
      le_trans (le_trans le_add_self le_self_add) hYι
    have h4 := coarseJ_le_of_column hT0 (by rw [hg]; positivity) h3 hnr hι (by lia) hy
      (b := b) (by lia)
    rw [hg] at h4
    calc _ ≤ T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := h4
      _ ≤ T ^ 4 * γ * (q * p) := by
        gcongr
        exact hexp2 (by norm_num [qibS]) (by lia)
      _ = 1 * (T ^ 4 * q) * γ * p := by ring
      _ ≤ C₁ * (T * ε + T ^ 4 * q) * γ * p := by gcongr; linarith
  · -- the cubes at and below the scale of the cutoff field
    have hYb : ∀ i ≤ m + qibDs d, QibYBound M ω T n i := fun i hi ↦ qibYBound_of_tiltY_le (hY i hi)
    obtain ⟨hZ, hE⟩ := good_inputs hg hT0 hγp hYb hnr hrm
    calc _ ≤ C₁ * (T ^ 4 * γ * (3 : ℝ) ^ (5 / 1024 * ((r : ℝ) - j))) :=
          hJ γ M hM hγ T hT hTγ ω hω y j b r (by lia) (by lia) (by lia) hsub (hE ι hι j y hy)
            fun k hk ↦ hZ k (by lia)
      _ ≤ C₁ * (T ^ 4 * γ * (q * p)) := by
        gcongr
        exact hexp2 le_rfl (by lia)
      _ = C₁ * (T ^ 4 * q) * γ * p := by ring
      _ ≤ C₁ * (T * ε + T ^ 4 * q) * γ * p := by gcongr; linarith

/-- **(e.ord6.fine), the fine errors on the good event.** If `Y_i ≤ T/w_i` for all `i ≤ m + D_*`,
then for `n ≤ r ≤ m` and `b + L + D ≤ r`,
`ℰ_{1/64}(□_r; a_b, σ̄_b) ≤ C (√(T ε) + T² 3^{-9 D/1024}) √γ`. -/
theorem exists_fine_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ L : ℤ, 2 ≤ L → ∀ ω : ℤ → ShellField d,
      Cutoff.LowerTailGood ω →
      ∀ n m : ℤ, (∀ i ≤ m + qibDs d, tiltY M ε L ω i ≤ ENNReal.ofReal (T / qibWeight n i)) →
      ∀ b r D : ℤ, n ≤ r → r ≤ m → 0 ≤ D → b + L + D ≤ r →
        homogErrorS (1 / 64) 1 0 r (coeffField M.nu b ω) (sigmaBar M b) ≤
          C * (Real.sqrt (T * ε) + T ^ 2 * (3 : ℝ) ^ (-(9 / 1024 * (D : ℝ)))) * Real.sqrt γ := by
  obtain ⟨C₁, γ₀, hC₁, hγ₀, hJ⟩ := exists_fine_coarseJ_le d hd cstar hcstar
  obtain ⟨Cw, hCw, hW⟩ := exists_error_le_of_coarseJ d (1 / 64) (23 / 1024) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨Cw * Real.sqrt C₁, γ₀, one_le_mul_of_one_le_of_one_le hCw (Real.one_le_sqrt.2 hC₁),
    hγ₀, ?_⟩
  intro γ M hM hγ T hT hTγ ε hε L hL ω hω n m hY b r D hnr hrm hD hbr
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hT0 : 0 ≤ T := by linarith
  refine (hW r _ (coeffField_isUniformlyElliptic M.nu_pos b ω (isBounded_cube _ r)) _
    (Annealed.sigmaBar M b).2 _ (by positivity)
    (hJ γ M hM hγ T hT hTγ ε hε L hL ω hω n m hY b r D hnr hrm hD hbr)).trans ?_
  set q : ℝ := (3 : ℝ) ^ (-(9 / 1024 * (D : ℝ))) with hq
  have hq2 : (3 : ℝ) ^ (-(18 / 1024 * (D : ℝ))) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast; ring
  have hsum : Real.sqrt (T * ε + T ^ 4 * q ^ 2) ≤ Real.sqrt (T * ε) + T ^ 2 * q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : Real.sqrt (T * ε) ^ 2 = T * ε := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ Real.sqrt (T * ε) * (T ^ 2 * q) := by positivity
    nlinarith only [h1, h2]
  rw [hq2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  calc _ ≤ Cw * (Real.sqrt C₁ * (Real.sqrt (T * ε) + T ^ 2 * q) * Real.sqrt γ) := by gcongr
    _ = _ := by ring

end QuenchedIntermittency.OrderTiltEvent
