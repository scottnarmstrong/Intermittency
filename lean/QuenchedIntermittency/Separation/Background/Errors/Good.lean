module

public import QuenchedIntermittency.Separation.Background.Errors.Jbound
import QuenchedIntermittency.Separation.Background.Errors.Geo
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.CountGeo.Family
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# From `Y_i ≤ T/w_i` to the bounds of the errors and the shells (*Quenched intermittency*, Lemma 10.1)

`sections/08-separation.tex:16`: on the good event `Y_i ≤ T 3^{s(n-i)_+/2}`.  This gives, for the
cubes of `𝒲_{ι,j}`, `ι ≤ r`, the bound `ℰ_s(Q; a_{j-2}, σ̄_{j-2})² ≤ T γ 3^{s(r-j)}`, and for the shells
`M_k(□_r)² ≤ T 3^{s(r-k)_+}` for `n ≤ r ≤ m`, `k ≤ m`.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The bound `Y_ι ≤ T 3^{s (n-ι)_+/2}` (that is, `Y_ι ≤ T/w_ι`). -/
@[expose] def QibYBound [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (T : ℝ) (n ι : ℤ) :
    Prop :=
  qibY M ω ι ≤ ENNReal.ofReal (T * (3 : ℝ) ^ (qibS * max ((n : ℝ) - ι) 0 / 2))

/-- `ℰ_s(Q; a_{j-2}, σ̄_{j-2})² ≤ T γ 3^{s(r-j)}` for `Q ∈ 𝒲_{ι,j}`, `ι ≤ r`, `n ≤ r`, from `Y_ι ≤ T/w_ι`. -/
theorem qibackA_err_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {n r ι j : ℤ} {T : ℝ}
    (hT : 0 ≤ T) (hγ : 0 < M.gamma) (hnr : n ≤ r) (hι : ι ≤ r) (hCd : 100 ≤ qibCd d)
    {y : Vec d} (hy : y ∈ whitneyCentres (qibCd d) ∅ 0 ι j) (hY : QibYBound M ω T n ι) :
    homogErrorS qibS 1 y j (fun z ↦ coeffField M.nu (j - 2) ω z) (sigmaBar M (j - 2)) ^ 2 ≤
      T * M.gamma * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := by
  have h5 := add_five_le_of_mem_whitneyCentres hCd hy
  obtain ⟨nn, rfl⟩ : ∃ nn : ℕ, j = ι - 1 - nn := ⟨(ι - 1 - j).toNat, by lia⟩
  set E := homogErrorS qibS 1 y (ι - 1 - nn) (fun z ↦ coeffField M.nu (ι - 1 - nn - 2) ω z)
    (sigmaBar M (ι - 1 - nn - 2)) ^ 2 with hE
  set w : ℝ := (3 : ℝ) ^ (qibS * max ((n : ℝ) - ι) 0 / 2) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  have hZY : countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 ι / ENNReal.ofReal M.gamma ≤ ENNReal.ofReal (T * w) :=
    le_trans (le_trans le_self_add le_self_add) hY
  have hZ : countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 ι ≤ ENNReal.ofReal M.gamma * ENNReal.ofReal (T * w) := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff (by simpa using hγ) ENNReal.ofReal_ne_top).1 hZY
  have hterm : ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((nn : ℝ) + 1)))) * ENNReal.ofReal E ≤
      countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 ι := by
    refine le_trans ?_ (ENNReal.le_tsum nn)
    gcongr
    exact le_iSup₂_of_le y hy le_rfl
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← ENNReal.ofReal_mul hγ.le] at *
  have hle := ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ.le (mul_nonneg hT hw0.le)) |>.1
    (hterm.trans hZ)
  have hs : 0 ≤ qibS := by norm_num [qibS]
  have hb : (3 : ℝ) ^ (-(qibS * ((nn : ℝ) + 1))) * (3 : ℝ) ^ (qibS * ((nn : ℝ) + 1)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hb0 : 0 ≤ (3 : ℝ) ^ (qibS * ((nn : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  have hE' : E ≤ (3 : ℝ) ^ (qibS * ((nn : ℝ) + 1)) * (M.gamma * (T * w)) := by
    calc E = (3 : ℝ) ^ (qibS * ((nn : ℝ) + 1)) *
          ((3 : ℝ) ^ (-(qibS * ((nn : ℝ) + 1))) * E) := by
          rw [← mul_assoc, mul_comm ((3 : ℝ) ^ (qibS * ((nn : ℝ) + 1))), hb, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hb0
  have hexp : w * (3 : ℝ) ^ (qibS * ((nn : ℝ) + 1)) ≤
      (3 : ℝ) ^ (qibS * ((r : ℝ) - ((ι - 1 - nn : ℤ) : ℝ))) := by
    rw [hw, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have hnr' : (n : ℝ) ≤ r := Int.cast_le.2 hnr
    have hι' : (ι : ℝ) ≤ r := Int.cast_le.2 hι
    have hm : max ((n : ℝ) - ι) 0 / 2 + ((nn : ℝ) + 1) ≤ r - (ι - 1 - nn) := by
      rcases max_cases ((n : ℝ) - ι) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    calc qibS * max ((n : ℝ) - ι) 0 / 2 + qibS * ((nn : ℝ) + 1)
        = qibS * (max ((n : ℝ) - ι) 0 / 2 + ((nn : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hs
  calc E ≤ _ := hE'
    _ = T * M.gamma * (w * (3 : ℝ) ^ (qibS * ((nn : ℝ) + 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg hT hγ.le)

/-- `M_k(□_r)² ≤ T 3^{s(r-k)_+}` at a point `z ∈ □_r`, from the bounds `Y_i ≤ T/w_i`, `i ≤ m + D_*`
(the central term of `Y_{k+D_*}` and the annuli `R_i`, `k + D_* ≤ i ≤ r`). -/
theorem qibackA_pt_sq_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {n m r k : ℤ} {T : ℝ}
    (hT : 0 ≤ T) (hnr : n ≤ r) (hrm : r ≤ m) (hk : k ≤ m)
    (hY : ∀ i ≤ m + qibDs d, QibYBound M ω T n i) {z : Vec d} (hz : z ∈ cube (0 : Vec d) r) :
    ENNReal.ofReal (countShellSize M.gamma k (ω k) z) ^ 2 ≤
      ENNReal.ofReal (T * (3 : ℝ) ^ (qibS * max ((r : ℝ) - k) 0)) := by
  have hs : 0 ≤ qibS := by norm_num [qibS]
  have hD : (0 : ℤ) ≤ qibDs d := by unfold qibDs; positivity
  by_cases hc : z ∈ cube (0 : Vec d) (k + qibDs d)
  · have h1 := hY (k + qibDs d) (by lia)
    have h2 : countShellSup M.gamma k (cube 0 (k + qibDs d)) (ω k) ^ 2 ≤ qibY M ω (k + qibDs d) := by
      unfold qibY
      rw [add_sub_cancel_right]
      exact le_trans le_add_self le_self_add
    refine ((pow_le_pow_left' (le_iSup₂_of_le z hc le_rfl) 2).trans (h2.trans h1)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hT)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hnr' : (n : ℝ) ≤ r := Int.cast_le.2 hnr
    have hD' : (0 : ℝ) ≤ qibDs d := by exact_mod_cast hD
    have hm : max ((n : ℝ) - ((k + qibDs d : ℤ) : ℝ)) 0 / 2 ≤ max ((r : ℝ) - k) 0 := by
      push_cast
      rcases max_cases ((n : ℝ) - (k + qibDs d)) 0 with ⟨h, h0⟩ | ⟨h, _⟩ <;> rw [h]
      · have := le_max_left ((r : ℝ) - k) 0
        linarith only [this, hnr', hD', h0]
      · exact le_trans (by norm_num) (le_max_right _ _)
    calc qibS * max ((n : ℝ) - ((k + qibDs d : ℤ) : ℝ)) 0 / 2
        = qibS * (max ((n : ℝ) - ((k + qibDs d : ℤ) : ℝ)) 0 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hs
  · obtain ⟨i, hi1, hi2, hi3⟩ := qibackA_exists_annulus hz hc
    have h1 := hY i (by lia)
    obtain ⟨nn, hnn⟩ : ∃ nn : ℕ, i - qibDs d - nn = k := ⟨(i - qibDs d - k).toNat, by lia⟩
    have h2 : ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + nn)))) *
        countShellSup M.gamma k (qibAnn d i) (ω k) ^ 2 ≤ qibY M ω i := by
      unfold qibY
      refine le_trans ?_ le_add_self
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun n : ℕ ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n)))) *
          countShellSup M.gamma (i - qibDs d - n) (qibAnn d i) (ω (i - qibDs d - n)) ^ 2) nn)
      rw [hnn]
    have hcast : (i : ℝ) - qibDs d - nn = k := by exact_mod_cast hnn
    have hb : ENNReal.ofReal ((3 : ℝ) ^ (qibS * ((qibDs d : ℝ) + nn))) *
        ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + nn)))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_add (by norm_num)]
      simp
    have h3 : countShellSup M.gamma k (qibAnn d i) (ω k) ^ 2 ≤
        ENNReal.ofReal ((3 : ℝ) ^ (qibS * ((qibDs d : ℝ) + nn))) *
          ENNReal.ofReal (T * (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2)) := by
      calc countShellSup M.gamma k (qibAnn d i) (ω k) ^ 2
          = ENNReal.ofReal ((3 : ℝ) ^ (qibS * ((qibDs d : ℝ) + nn))) *
            (ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + nn)))) *
              countShellSup M.gamma k (qibAnn d i) (ω k) ^ 2) := by rw [← mul_assoc, hb, one_mul]
        _ ≤ _ := by gcongr; exact h2.trans h1
    refine ((pow_le_pow_left' (le_iSup₂_of_le z hi3 le_rfl) 2).trans h3).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw0 : (0 : ℝ) ≤ (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2) := Real.rpow_nonneg (by norm_num) _
    calc (3 : ℝ) ^ (qibS * ((qibDs d : ℝ) + nn)) * (T * (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2))
        = T * ((3 : ℝ) ^ (qibS * ((qibDs d : ℝ) + nn)) *
            (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2)) := by ring
      _ ≤ T * (3 : ℝ) ^ (qibS * max ((r : ℝ) - k) 0) := by
        refine mul_le_mul_of_nonneg_left ?_ hT
        rw [← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hnr' : (n : ℝ) ≤ r := Int.cast_le.2 hnr
        have hi2' : (i : ℝ) ≤ r := Int.cast_le.2 hi2
        have hD' : (0 : ℝ) ≤ qibDs d := by exact_mod_cast hD
        have hm : (qibDs d : ℝ) + nn + max ((n : ℝ) - i) 0 / 2 ≤ max ((r : ℝ) - k) 0 := by
          refine le_trans ?_ (le_max_left _ _)
          rcases max_cases ((n : ℝ) - i) 0 with ⟨h, h0⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
        calc qibS * ((qibDs d : ℝ) + nn) + qibS * max ((n : ℝ) - i) 0 / 2
            = qibS * ((qibDs d : ℝ) + nn + max ((n : ℝ) - i) 0 / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hm hs

/-- The pointwise size of the shell: `M_k(□_r) ≤ √T 3^{s(r-k)_+/2}` at `z ∈ □_r`, `k ≤ m`. -/
theorem qibackA_pt_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {n m r k : ℤ} {T : ℝ}
    (hT : 0 ≤ T) (hnr : n ≤ r) (hrm : r ≤ m) (hk : k ≤ m)
    (hY : ∀ i ≤ m + qibDs d, QibYBound M ω T n i) {z : Vec d} (hz : z ∈ cube (0 : Vec d) r) :
    countShellSize M.gamma k (ω k) z ≤ qibZetaBound T r k := by
  have hsq := qibackA_pt_sq_le M ω hT hnr hrm hk hY hz
  set γ := M.gamma with hγ
  set ζ := qibZetaBound T r k with hζ
  have hζ2 : ζ ^ 2 = T * (3 : ℝ) ^ (qibS * max ((r : ℝ) - k) 0) := by
    rw [hζ, qibZetaBound, mul_pow, Real.sq_sqrt hT, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  have hζ0 : 0 ≤ ζ := by rw [hζ, qibZetaBound]; positivity
  have hpt0 : 0 ≤ countShellSize γ k (ω k) z := by
    have ha0 : 0 ≤ matrixOperatorNorm (ω k z) := Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _
    have hb0 := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (ω k) z)
    have hc0 := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω k) z)
    unfold countShellSize
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)
  rw [← ENNReal.ofReal_pow hpt0] at hsq
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsq
  exact (pow_le_pow_iff_left₀ hpt0 hζ0 (by norm_num)).1 (hζ2 ▸ h)

/-- On the good event the shells satisfy `M_k(□_r) ≤ √T 3^{s(r-k)_+/2}` for `k ≤ m` (08:16). -/
theorem qibackA_shellBound [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {n m r : ℤ} {T : ℝ}
    (hT : 0 ≤ T) (hnr : n ≤ r) (hrm : r ≤ m)
    (hY : ∀ i ≤ m + qibDs d, QibYBound M ω T n i) :
    ∀ k ≤ m, countShellSup M.gamma k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k) :=
  fun _ hk ↦ iSup₂_le fun _ hz ↦ ENNReal.ofReal_le_ofReal (qibackA_pt_le M ω hT hnr hrm hk hY hz)

end QuenchedIntermittency.Separation
