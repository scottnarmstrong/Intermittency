module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.TwoLevel.Defs.ShellBand
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.AddSkew
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.BandSize
import QuenchedIntermittency.Ext.UpdB.Shells.TopLayers

/-! # The error of a cube after a change of the cutoff

Steps D5.3 and D5.4 of `sections/13-bshells.tex`: on a cube `Q = y + □_i ⊆ □_r`, with shells of size
at most `H` on `□_r`, the errors of `(𝐚_i, σ̄_i)` and of `(𝐚_q, σ̄_q)`, `i ≤ q ≤ i + 7L`, differ by
at most `C L H √γ` up to a constant factor, and the error of `𝐚_m - (𝐤_m - 𝐤_r)_{□_r}` on `□_r` is at
most `C (ℰ(□_r; 𝐚_r, σ̄_r) + H √γ)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

private theorem coeffField_diff (ν : ℝ) (ω : ℤ → ShellField d) (i q : ℤ) :
    (fun x ↦ coeffField ν q ω x - coeffField ν i ω x) = shellBand ω i q := funext fun x ↦ by
  rw [coeffField_eq_add_shellBand ν ω i q x, add_sub_cancel_left]

/-- **The change of the cutoff on a cube**, in both directions. -/
theorem exists_error_cutoff_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 32) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ L : ℕ, 1 ≤ L → 7 * L * Real.sqrt γ ≤ 1 → ∀ H : ℝ, 1 ≤ H → C * (L * H * Real.sqrt γ) ≤ 1 →
      ∀ (ω : ℤ → ShellField d) (y : Vec d) (i q r : ℤ), i ≤ q → q ≤ i + 7 * L →
      cube y i ⊆ cube 0 r →
      (∀ k, i < k → k ≤ q → shellSize γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal H) →
      (homogErrorS s 1 y i (coeffField M.nu i ω) (sigmaBar M i) ≤ 1 →
        homogErrorS s 1 y i (coeffField M.nu q ω) (sigmaBar M q) ≤
          C * (homogErrorS s 1 y i (coeffField M.nu i ω) (sigmaBar M i) + L * H * Real.sqrt γ)) ∧
      (homogErrorS s 1 y i (coeffField M.nu q ω) (sigmaBar M q) ≤ 1 →
        homogErrorS s 1 y i (coeffField M.nu i ω) (sigmaBar M i) ≤
          C * (homogErrorS s 1 y i (coeffField M.nu q ω) (sigmaBar M q) + L * H * Real.sqrt γ)) := by
  obtain ⟨A, hA, hadd⟩ := exists_error_add_skew_le d hd hs hs'
  obtain ⟨S, g, hS, hg, hratio⟩ := abs_sigmaBar_ratio_sub_one_le d hc
  set D : ℝ := (2 + d * d) * 7 * S with hD
  have hdd : (0 : ℝ) ≤ d * d := by positivity
  have hD2 : 2 * S ≤ D := by rw [hD]; nlinarith
  refine ⟨4 * (A * D), min g 1, by nlinarith, lt_min hg one_pos, ?_⟩
  intro M γ hM hγ L hL hLγ H hH hsmall ω y i q r hiq hqi hsub hω
  obtain ⟨rfl, hcs, -⟩ := hM
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ1 : M.gamma ≤ 1 := hγ.trans (min_le_right _ _)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt M.gamma := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  rw [← ha] at hsmall hLγ ⊢
  have hr (k l : ℤ) (h1 : k ≤ l) (h2 : l ≤ k + 7 * L) := hratio M hcs (hγ.trans (min_le_left _ _)) hγ1
    k l (7 * L) h1 (by exact_mod_cast (by omega : l - k ≤ 7 * L)) (ha ▸ hLγ)
  obtain ⟨hr1, hr2, hr3⟩ := hr i q hiq hqi
  have hr4 := (hr q q le_rfl (by omega)).2.2
  rw [← ha] at hr1 hr3 hr4
  have hσi : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have hσq : 0 < sigmaBar M q := (Annealed.sigmaBar M q).2
  have hLH : a ≤ L * H * a := le_mul_of_one_le_left ha0 (one_le_mul_of_one_le_of_one_le hL1 hH)
  have hX0 : 0 ≤ L * H * a := ha0.trans hLH
  have hX : D * (L * H * a) ≤ 1 / 4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ D) hX0]
  -- the sizes of the band for a comparator `σ`
  have hsize (σ : ℝ) (hσ : 0 < σ) (h : σ⁻¹ * (3 : ℝ) ^ (M.gamma * (q : ℝ)) ≤ S * a) :
      (skewSize σ i (cube y i) (shellBand ω i q)).toReal ≤ D * (L * H * a) ∧
      σ⁻¹ * matrixOperatorNorm (volumeAverageMat (cube y i) (shellBand ω i q)) ≤
        D * (L * H * a) := by
    have h1 := band_size_le hγ0.le hσ (zero_le_one.trans hH) hiq hsub hω
    have h2 : (2 + d * d) * (((q : ℝ) - i) * H * (σ⁻¹ * (3 : ℝ) ^ (M.gamma * (q : ℝ)))) ≤
        D * (L * H * a) := by
      have h3 : (q : ℝ) - i ≤ 7 * L := by exact_mod_cast (by omega : q - i ≤ 7 * L)
      calc _ ≤ (2 + d * d) * ((7 * L) * H * (S * a)) := by gcongr
        _ = _ := by rw [hD]; ring
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  have hb := (compare_cube_domain y i).1
  have hell (l : ℤ) := coeffField_isUniformlyElliptic M.nu_pos l ω hb.isBoundedDomain.isBounded
  have hC {E E' : ℝ} (hE : 0 ≤ E) (h : E' ≤ A * (E + D * (L * H * a))) :
      E' ≤ 4 * (A * D) * (E + L * H * a) := by
    have h1 : 1 ≤ D := by linarith
    have h2 : E + D * (L * H * a) ≤ D * (E + L * H * a) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hA)
    have h4 : 0 ≤ A * (D * (E + L * H * a)) := by positivity
    linarith
  have hfield (k l : ℤ) : (fun x ↦ coeffField M.nu k ω x +
      (coeffField M.nu l ω x - coeffField M.nu k ω x)) = coeffField M.nu l ω :=
    funext fun x ↦ add_sub_cancel _ _
  constructor <;> intro hE
  · have h := hadd y i _ _ hσi hσq (coeffField M.nu i ω)
      (fun x ↦ coeffField M.nu q ω x - coeffField M.nu i ω x) (hell i) (by rw [hfield]; exact hell q)
      (rootNear_isSkewW2Infty M.nu q i ω hb.convex hb.isBoundedDomain.isBounded) hE _ hX
    rw [hfield, coeffField_diff] at h
    refine hC (homogErrorS_nonneg hs ..) (h (hsize _ hσi hr3).1 (hsize _ hσi hr3).2 ?_)
    nlinarith
  · have h := hadd y i _ _ hσq hσi (coeffField M.nu q ω)
      (fun x ↦ coeffField M.nu i ω x - coeffField M.nu q ω x) (hell q) (by rw [hfield]; exact hell i)
      (rootNear_isSkewW2Infty M.nu i q ω hb.convex hb.isBoundedDomain.isBounded) hE _ hX
    have hneg : (fun x ↦ coeffField M.nu i ω x - coeffField M.nu q ω x) =
        fun x ↦ -shellBand ω i q x := by
      rw [← coeffField_diff M.nu]
      exact funext fun x ↦ (neg_sub _ _).symm
    rw [hfield, hneg, skewSize_neg, matrixOperatorNorm_average_neg] at h
    refine hC (homogErrorS_nonneg hs ..) (h (hsize _ hσq hr4).1 (hsize _ hσq hr4).2 ?_)
    have h1 : |sigmaBar M i / sigmaBar M q - 1| =
        |sigmaBar M q / sigmaBar M i - 1| * (sigmaBar M i / sigmaBar M q) := by
      rw [← abs_of_pos (div_pos hσi hσq), ← abs_mul, abs_of_pos (div_pos hσi hσq), abs_sub_comm]
      congr 1
      field_simp
    have h2 : sigmaBar M i / sigmaBar M q ≤ 2 := (div_le_iff₀ hσq).2 hr2
    rw [h1]
    have h3 := mul_le_mul hr1 h2 (div_pos hσi hσq).le (by positivity)
    nlinarith

/-- **The shells above the cube `□_r`**, centred on the cube. -/
theorem exists_error_tilde_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 32) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ H : ℝ, 0 ≤ H → C * (H * Real.sqrt γ) ≤ 1 → ∀ (ω : ℤ → ShellField d) (r m : ℤ), r ≤ m →
      (∀ k, r < k → k ≤ m → shellSize γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal H) →
      homogErrorS s 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤ 1 →
      homogErrorS s 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤
        C * (homogErrorS s 1 0 r (coeffField M.nu r ω) (sigmaBar M r) + H * Real.sqrt γ) := by
  obtain ⟨A, hA, hadd⟩ := exists_error_add_centred_le d hd hs hs'
  obtain ⟨S, g, hS, hg, hratio⟩ := abs_sigmaBar_ratio_sub_one_le d hc
  refine ⟨36 * (A * S), min g (1 / 2), by nlinarith, lt_min hg (by norm_num), ?_⟩
  intro M γ hM hγ H hH hsmall ω r m hrm hω hE
  obtain ⟨rfl, hcs, -⟩ := hM
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ1 : M.gamma ≤ 1 / 2 := hγ.trans (min_le_right _ _)
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hr := (hratio M hcs (hγ.trans (min_le_left _ _)) (by linarith) r r 0 le_rfl (by simp)
    (by simp)).2.2
  have hB := band_above_size_le hγ0.le hγ1 hσ hH (zero_le_one.trans hS) hrm hω hr
  have hb := (compare_cube_domain (0 : Vec d) r).1
  have hell (l : ℤ) := coeffField_isUniformlyElliptic M.nu_pos l ω hb.isBoundedDomain.isBounded
  have hHa : 0 ≤ H * Real.sqrt M.gamma := by positivity
  have hB' : 36 * (S * Real.sqrt M.gamma * H) ≤ 36 * S * (H * Real.sqrt M.gamma) := by
    apply le_of_eq; ring
  have hSA : S * (H * Real.sqrt M.gamma) ≤ A * S * (H * Real.sqrt M.gamma) := by
    have := mul_le_mul_of_nonneg_right hA (mul_nonneg (zero_le_one.trans hS) hHa)
    linarith
  have hfield : (fun x ↦ coeffField M.nu r ω x +
      (coeffField M.nu m ω x - coeffField M.nu r ω x)) = coeffField M.nu m ω :=
    funext fun x ↦ add_sub_cancel _ _
  have h := (hadd 0 r _ hσ (coeffField M.nu r ω)
    (fun x ↦ coeffField M.nu m ω x - coeffField M.nu r ω x) (hell r) (by rw [hfield]; exact hell m)
    (rootNear_isSkewW2Infty M.nu m r ω hb.convex hb.isBoundedDomain.isBounded) hE
    (by rw [coeffField_diff]; linarith)).2
  have ht : (fun x ↦ coeffField M.nu r ω x + (coeffField M.nu m ω x - coeffField M.nu r ω x -
      volumeAverageMat (cube 0 r) fun x ↦ coeffField M.nu m ω x - coeffField M.nu r ω x)) =
      Separation.qibTilde M.nu ω m r := funext fun x ↦ by
    rw [Separation.qibTilde, ← add_sub_assoc, add_sub_cancel]
  rw [ht, coeffField_diff] at h
  have hE0 := homogErrorS_nonneg hs (1 : Mat d) 0 r (coeffField M.nu r ω) (sigmaBar M r)
  refine h.trans ?_
  have h1 : A * homogErrorS s 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
      36 * (A * S) * homogErrorS s 1 0 r (coeffField M.nu r ω) (sigmaBar M r) := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left (hB.trans hB') (zero_le_one.trans hA)
  linarith

end QuenchedIntermittency.ShellGoodErrors
