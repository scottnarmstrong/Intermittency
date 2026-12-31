module

public import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Columns
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Cutoff
import AnomalousScaling.Ext.HighOrder.Count.WhitneyDepth
import AnomalousScaling.Prelim.Count.WhitneyError
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Model.Basic.Elliptic
import AnomalousScaling.Model.Basic.Domains

/-!
# The block Whitney estimate

Step 5c of Section 11, `(e.ord5.wh)` (`sections/12-order.tex:167–172`). The bound for `e(r)` is AZ's
`pre_count_whitney_error_s` at `s = 2^{-10}`. The bound for `E^f_j(r)` sums over the leaves
`Q ∈ 𝒲_{ι,a}`: those with `a ≥ b + L_h` have the homogenized column, and the others have depth
`r - a ≥ (r - b - L_h)_+`, which gives the gain `3^{-20s(r-b-L_h)_+}`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The square root of the bound for the squared error: the homogenized part and the part with the
depth gain are separated, and the homogenized column is allowed to be infinite. -/
private theorem ofReal_le_of_sq_le {C E A g u v w : ℝ} {H : ℝ≥0∞} (hC : 1 ≤ C) (hA : 0 ≤ A)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (hAw : A ≤ w ^ 2) (hguv : g = u ^ 2) (hu : 0 ≤ u) (hv : v = u * w)
    (h : H ≠ ∞ → E ^ 2 ≤ C * (H.toReal + A * g)) :
    ENNReal.ofReal E ≤ ENNReal.ofReal C * (H ^ (1 / 2 : ℝ) + ENNReal.ofReal v) := by
  have hC0 := zero_lt_one.trans_le hC
  rcases eq_or_ne H ∞ with rfl | hH
  · rw [ENNReal.top_rpow_of_pos (by norm_num), top_add,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC0).ne']
    exact le_top
  have hHr : 0 ≤ H.toReal := ENNReal.toReal_nonneg
  have hroot : H ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt H.toReal) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hHr (by norm_num),
      ENNReal.ofReal_toReal hH]
  have hv0 : 0 ≤ v := hv ▸ mul_nonneg hu hw
  rw [hroot, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) hv0, ← ENNReal.ofReal_mul hC0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ((h hH).trans ?_) (by positivity))
  have hAg : A * g ≤ v ^ 2 := by
    rw [hv, mul_pow, ← hguv, mul_comm]
    exact mul_le_mul_of_nonneg_left hAw hg
  have hsum : H.toReal + A * g ≤ (Real.sqrt H.toReal + v) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hHr]
    linarith only [hAg, mul_nonneg (Real.sqrt_nonneg H.toReal) hv0]
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ hC two_ne_zero) hsum
    (add_nonneg hHr (mul_nonneg hA hg)) (by positivity)

/-- **`(e.ord5.wh)`** (`12-order.tex:167–172`), at `s = 2^{-10}`. Here `X = Ξ_r` is the sum of AZ's
column `Z_ι` and of the middle column `Z^m_ι` (cutoffs in `(a - L_h, a - 2]`), `P = Π_r`,
`G = γ (1 + |log γ|²)`, and `H = ε_h Ξ^h_r` is the sum of the columns with the cutoffs
`b ≤ a - L_h`, so that `H^{1/2} = √ε_h (Ξ^h_r)^{1/2}`. On one event of full measure, for all centres
`x`, all `L_h ≥ 2` and all scales `r` with `X, P ≤ 1`: the error on `x + □_r` of every centred field
`a_m - (k_m - k_r)_{x+□_r}`, `m ≥ r`, and the error of the field with every cutoff `b ≤ r + 1`. The
constant does not depend on `L_h`. -/
theorem blockWhitney_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (x : Vec d) (Lh : ℤ), 2 ≤ Lh → ∀ r : ℤ,
          let s : ℝ := 1 / 1024
          let X := whitneyColumnSum s (fun ι ↦ countZS s Cd M.nu (sigmaBar M) ∅ ω x ι +
            whitneyResponseColumn s Cd M.nu (sigmaBar M) (fun a ↦ Set.Ioc (a - Lh) (a - 2)) ω x ι) r
          let H := whitneyColumnSum s
            (whitneyResponseColumn s Cd M.nu (sigmaBar M) (fun a ↦ Set.Iic (a - Lh)) ω x) r
          let P := countPsiS s γ ∅ ω x r
          let G := γ * (1 + |Real.log γ| ^ 2)
          X ≤ 1 → P ≤ 1 →
          (∀ m : ℤ, r ≤ m →
            homogErrorS (1 / 64) 1 x r (fun y ↦ coeffField M.nu m ω y - volumeAverageMat (cube x r)
              (fun z ↦ coeffField M.nu m ω z - coeffField M.nu r ω z)) (sigmaBar M r) ^ 2 ≤
              C * (X.toReal + P.toReal + G ^ 2)) ∧
          ∀ b : ℤ, b ≤ r + 1 →
            ENNReal.ofReal (homogErrorS (1 / 64) 1 x r (fun z ↦ coeffField M.nu b ω z)
                (sigmaBar M b)) ≤
              ENNReal.ofReal C * (H ^ (1 / 2 : ℝ) + ENNReal.ofReal
                ((3 : ℝ) ^ (-10 * s * max 0 ((r : ℝ) - b - Lh)) *
                  (Real.sqrt X.toReal + Real.sqrt P.toReal + G))) := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, h₁⟩ := pre_count_whitney_error_s d hd cstar hcstar Cd hCd
    (1 / 1024) (1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, γ₂, hC₂, hγ₂, h₂⟩ := coarseJ_cutoff_le d hd (s := 1 / 1024) hcstar
    (by norm_num) (by norm_num)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₃, hC₃, h₃⟩ := pre_count_error_le_of_whitney_depth d Cd hCd (1 / 64)
    (12 * (1 / 1024)) (by norm_num) (by norm_num) (by linarith only [hd'])
  have hC₂0 := zero_le_one.trans hC₂
  have hC₂₃ : 1 ≤ C₃ * C₂ := one_le_mul_of_one_le_of_one_le hC₃ hC₂
  refine ⟨max C₁ (C₃ * C₂), min γ₁ γ₂, hC₁.trans (le_max_left ..), lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ
  filter_upwards [h₁ γ M hM (hγ.trans (min_le_left ..)), Cutoff.ae_lowerTailGood M]
    with ω hω hgood x Lh hLh r s X H P G hX hP
  have hs : (0 : ℝ) < s := by norm_num [s]
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hXt : X ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hX
  have hX1 : X.toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hX).trans_eq ENNReal.toReal_one
  have hG0 : 0 ≤ G := by positivity
  have hZX : countXiS s Cd M.nu (sigmaBar M) ∅ ω x r ≤ X :=
    whitneyColumnSum_mono s (fun _ ↦ le_self_add) r
  have hmidX : whitneyColumnSum s (whitneyResponseColumn s Cd M.nu (sigmaBar M)
      (fun a ↦ Set.Ioc (a - Lh) (a - 2)) ω x) r ≤ X :=
    whitneyColumnSum_mono s (fun _ ↦ le_add_self) r
  let A := X.toReal + P.toReal + G ^ 2
  have hXr : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have hPr : 0 ≤ P.toReal := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by positivity
  have hXA : X.toReal ≤ A := by
    dsimp only [A]
    linarith only [hPr, sq_nonneg G]
  refine ⟨fun m hrm ↦ ?_, fun b hb ↦ ?_⟩
  · have h := (hω ∅ x r m hrm (hZX.trans hX) hP).2
    rw [pathCentre_empty] at h
    refine h.trans (mul_le_mul (le_max_left ..) ?_ (by positivity)
      (zero_le_one.trans (hC₁.trans (le_max_left ..))))
    exact add_le_add_left (add_le_add_left (ENNReal.toReal_mono hXt hZX) _) _
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  let N := (r - b - Lh).toNat
  have hN : (N : ℝ) = max 0 ((r : ℝ) - b - Lh) := by
    have h : (N : ℤ) = max 0 (r - b - Lh) := by omega
    exact_mod_cast h
  let w := Real.sqrt X.toReal + Real.sqrt P.toReal + G
  have hAw : A ≤ w ^ 2 := by
    have h1 := Real.sq_sqrt hXr
    have h2 := Real.sq_sqrt hPr
    have h3 := Real.sqrt_nonneg X.toReal
    have h4 := Real.sqrt_nonneg P.toReal
    dsimp only [A, w]
    nlinarith only [h1, h2, mul_nonneg h3 h4, mul_nonneg h3 hG0, mul_nonneg h4 hG0]
  have hsq : (3 : ℝ) ^ (-(2 * (1 / 64) - 12 * (1 / 1024)) * (N : ℝ)) =
      ((3 : ℝ) ^ (-10 * s * max 0 ((r : ℝ) - b - Lh))) ^ 2 := by
    rw [sq_three_rpow, hN]
    congr 1
    dsimp only [s]
    ring
  refine ofReal_le_of_sq_le (hC₂₃.trans (le_max_right ..)) hA (Real.rpow_nonneg (by norm_num) _)
    (by positivity) hAw hsq (Real.rpow_nonneg (by norm_num) _) rfl fun hH ↦ ?_
  have hHr : 0 ≤ H.toReal := ENNReal.toReal_nonneg
  have hell : IsUniformlyElliptic (rotCube 1 (pathCentre ∅ r x) r) (coeffField M.nu b ω) :=
    coeffField_isUniformlyElliptic M.nu_pos b ω (rotCube_isDomain hR _ r).2.1
  -- a column bound, read as a bound between real numbers
  have hread {J : ℝ} {Y : ℝ≥0∞} {a : ℤ} (hY : Y ≠ ∞)
      (h : ENNReal.ofReal J ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * ((r : ℝ) - a))) * Y) :
      J ≤ (3 : ℝ) ^ (s * ((r : ℝ) - a)) * Y.toReal := by
    have h3 : 0 ≤ (3 : ℝ) ^ (s * ((r : ℝ) - a)) := Real.rpow_nonneg (by norm_num) _
    rw [← ENNReal.ofReal_toReal hY, ← ENNReal.ofReal_mul h3] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3 ENNReal.toReal_nonneg)).1 h
  have hmain := h₃ ∅ x r 1 hR (coeffField M.nu b ω) hell (sigmaBar M b)
    (Annealed.sigmaBar M b).2 (C₂ * H.toReal) (C₂ * A) (by positivity) (by positivity) N ?_
  · rw [pathCentre_empty] at hmain
    refine hmain.trans ?_
    rw [mul_assoc C₂ A, ← mul_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  intro ι hι a y hy hsub
  rw [pathCentre_empty] at hsub
  rw [compare_rotCube_one]
  have har : a ≤ r := by
    have := add_five_le_of_mem_whitneyCentres hCd hy
    omega
  have hdepth : 0 ≤ s * ((r : ℝ) - a) := mul_nonneg hs.le (sub_nonneg.2 (Int.cast_le.2 har))
  have hexp : (3 : ℝ) ^ (s * ((r : ℝ) - a)) ≤ (3 : ℝ) ^ (12 * s * ((r : ℝ) - a)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hdepth])
  have h3 : 0 ≤ (3 : ℝ) ^ (12 * s * ((r : ℝ) - a)) := Real.rpow_nonneg (by norm_num) _
  by_cases hfine : b ≤ a - Lh
  · -- the homogenized column
    have h := hread hH (ofReal_coarseJ_le_whitneyColumnSum s hCd M.nu (sigmaBar M)
      (fun a ↦ Set.Iic (a - Lh)) ω x hι hy hfine)
    refine h.trans ((mul_le_mul hexp ?_ hHr h3).trans_eq (mul_comm _ _))
    refine (le_mul_of_one_le_left hHr hC₂).trans (le_add_of_nonneg_right ?_)
    split_ifs
    · positivity
    · exact le_rfl
  have hNa : (N : ℤ) ≤ r - a := by omega
  rw [ite_eq_left hNa]
  have hfin {J : ℝ} (h : J ≤ C₂ * A * (3 : ℝ) ^ (12 * s * ((r : ℝ) - a))) :
      J ≤ (C₂ * H.toReal + C₂ * A) * (3 : ℝ) ^ (12 * s * ((r : ℝ) - a)) :=
    h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h3)
  apply hfin
  by_cases hmid : b ≤ a - 2
  · -- the middle column
    have h := hread hXt ((ofReal_coarseJ_le_whitneyColumnSum s hCd M.nu (sigmaBar M)
      (fun a ↦ Set.Ioc (a - Lh) (a - 2)) ω x hι hy ⟨not_le.1 hfine, hmid⟩).trans
        (mul_le_mul_right hmidX _))
    refine h.trans ((mul_le_mul hexp ?_ hXr h3).trans_eq (mul_comm _ _))
    exact hXA.trans (le_mul_of_one_le_left hA hC₂)
  · -- the cutoff is above the scale of the cube
    exact h₂ γ M hM (hγ.trans (min_le_right ..)) ω hgood x y a b r har (by omega) hb hsub hP
      X.toReal hXr hX1 (hread hXt ((ofReal_homogErrorS_sq_le_countXiS s hCd M.nu (sigmaBar M) ∅ ω x
        hι hy).trans (mul_le_mul_right hZX _)))

end QuenchedIntermittency
