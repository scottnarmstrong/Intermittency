module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Radial
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Homogeneous kernels of degree `-d`

Bounds and Lipschitz estimates for `ĝ(w) = g(w/|w|) |w|^{-d}`, and the integrals of `|w|^{-d}` and
`|w|^{-d-1}` over annuli (Step D3 of `sections/13-bshells.tex`, lines 214–217). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Set
open AnomalousScaling SpontaneousStochasticity.Newton IntermittentField.Dimension IntermittentField
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

theorem quad_vecNorm_smul (c : ℝ) (x : Vec d) : vecNorm (c • x) = |c| * vecNorm x :=
  norm_smul c (WithLp.toLp 2 x)

theorem abs_vecNorm_sub_le (x y : Vec d) : |vecNorm x - vecNorm y| ≤ vecNorm (x - y) :=
  abs_norm_sub_norm_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem vecNorm_triangle (x y : Vec d) : vecNorm (x + y) ≤ vecNorm x + vecNorm y :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem continuous_vecNorm : Continuous (vecNorm : Vec d → ℝ) := by unfold vecNorm; fun_prop

theorem vecNorm_normalize_le (w : Vec d) : vecNorm ((vecNorm w)⁻¹ • w) ≤ 1 := by
  rw [quad_vecNorm_smul, abs_inv, abs_of_nonneg (vecNorm_nonneg w)]
  exact inv_mul_le_one

/-- The homogeneous function `g(w/|w|) |w|^{-d}`. -/
@[expose] noncomputable def homogKernel (g : Vec d → ℝ) (w : Vec d) : ℝ :=
  g ((vecNorm w)⁻¹ • w) * (vecNorm w ^ d)⁻¹

theorem dipoleKernel_eq (i b : Fin d) : dipoleKernel i b = homogKernel (dipoleAngle i b) := rfl

theorem homogKernel_smul (g : Vec d → ℝ) {c : ℝ} (hc : 0 < c) (w : Vec d) :
    c ^ d * homogKernel g (c • w) = homogKernel g w := by
  rw [homogKernel, homogKernel, quad_vecNorm_smul, abs_of_pos hc, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul, mul_pow, mul_inv]
  field_simp

private theorem normalize_sub_le {w z : Vec d} (hw : 0 < vecNorm w) (hz : 0 < vecNorm z) :
    vecNorm ((vecNorm w)⁻¹ • w - (vecNorm z)⁻¹ • z) ≤ 2 * (vecNorm w)⁻¹ * vecNorm (w - z) := by
  have e : (vecNorm w)⁻¹ • w - (vecNorm z)⁻¹ • z =
      (vecNorm w)⁻¹ • (w - z) + ((vecNorm w)⁻¹ - (vecNorm z)⁻¹) • z := by
    rw [smul_sub, sub_smul]
    abel
  rw [e]
  refine (vecNorm_triangle _ _).trans ?_
  rw [quad_vecNorm_smul, quad_vecNorm_smul, abs_of_pos (inv_pos.2 hw)]
  have h : |(vecNorm w)⁻¹ - (vecNorm z)⁻¹| * vecNorm z ≤ (vecNorm w)⁻¹ * vecNorm (w - z) := by
    have e2 : ((vecNorm w)⁻¹ - (vecNorm z)⁻¹) * vecNorm z = (vecNorm w)⁻¹ * (vecNorm z - vecNorm w) := by
      field_simp
    have e3 : |(vecNorm w)⁻¹ - (vecNorm z)⁻¹| * vecNorm z =
        |((vecNorm w)⁻¹ - (vecNorm z)⁻¹) * vecNorm z| := by rw [abs_mul, abs_of_pos hz]
    rw [e3, e2, abs_mul, abs_of_pos (inv_pos.2 hw), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_vecNorm_sub_le w z) (inv_pos.2 hw).le
  linarith

/-- The size and the Lipschitz estimate of a homogeneous kernel of degree `-d`. -/
theorem exists_homogKernel_bounds {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Vec d, |homogKernel g w| ≤ C * (vecNorm w ^ d)⁻¹ ∧
      ∀ z : Vec d, 0 < vecNorm w → 2 * vecNorm (w - z) ≤ vecNorm w →
        |homogKernel g w - homogKernel g z| ≤ C * vecNorm (w - z) * (vecNorm w ^ (d + 1))⁻¹ := by
  let K := Metric.closedBall (0 : Vec d) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hg.continuous_fderiv (by simp)).continuousOn
  have hmem (w : Vec d) : (vecNorm w)⁻¹ • w ∈ K :=
    mem_closedBall_zero_iff.2 ((norm_le_vecNorm _).trans (vecNorm_normalize_le w))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp [K]))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp [K]))
  have hlip {x y : Vec d} (hx : x ∈ K) (hy : y ∈ K) : |g x - g y| ≤ D * vecNorm (x - y) :=
    ((convex_closedBall (0 : Vec d) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hg.differentiable (by simp) u) hD hy hx).trans
      (mul_le_mul_of_nonneg_left (norm_le_vecNorm _) hD0)
  refine ⟨A + 2 * D * 2 ^ d + A * (2 * d * 2 ^ d) + 1, by positivity, fun w ↦ ⟨?_, fun z hw hwz ↦ ?_⟩⟩
  · rw [homogKernel, abs_mul, abs_of_nonneg (inv_nonneg.2 (pow_nonneg (vecNorm_nonneg w) d))]
    refine mul_le_mul_of_nonneg_right ((hA _ (hmem w)).trans ?_)
      (inv_nonneg.2 (pow_nonneg (vecNorm_nonneg w) d))
    have : 0 ≤ 2 * D * 2 ^ d + A * (2 * d * 2 ^ d) + 1 := by positivity
    linarith
  set n := vecNorm (w - z)
  have hn : 0 ≤ n := vecNorm_nonneg _
  have hzw := abs_le.1 (abs_vecNorm_sub_le w z)
  have hz : 0 < vecNorm z := by linarith [hzw.2]
  set a := (vecNorm w)⁻¹ with ha
  set b := (vecNorm z)⁻¹ with hb
  have ha0 : 0 < a := inv_pos.2 hw
  have hb0 : 0 < b := inv_pos.2 hz
  have hba : b ≤ 2 * a := by
    rw [ha, hb, inv_le_comm₀ hz (by positivity), mul_inv, inv_inv]
    linarith [hzw.2]
  have hab : |a - b| ≤ 2 * a ^ 2 * n := by
    have e : a - b = a * b * (vecNorm z - vecNorm w) := by
      rw [ha, hb]
      field_simp
    rw [e, abs_mul, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
    calc a * b * |vecNorm w - vecNorm z| ≤ a * (2 * a) * n :=
          mul_le_mul (mul_le_mul_of_nonneg_left hba ha0.le) (abs_vecNorm_sub_le w z) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hpow : |a ^ d - b ^ d| ≤ 2 * d * 2 ^ d * a ^ (d + 1) * n := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    refine (abs_pow_sub_pow_le a b (m + 1)).trans ?_
    have hmax : max |a| |b| ≤ 2 * a := by
      rw [abs_of_pos ha0, abs_of_pos hb0]
      exact max_le (by linarith) hba
    have h1 : max |a| |b| ^ (m + 1 - 1) ≤ (2 * a) ^ m := by
      rw [Nat.add_sub_cancel]
      exact pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax m
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) h1 (by positivity)
      (by positivity)).trans ?_
    rw [mul_pow, pow_succ 2 m]
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) * 2 ^ m * a ^ (m + 1 + 1) * n := by positivity
    have e : 2 * a ^ 2 * n * ((m + 1 : ℕ) : ℝ) * (2 ^ m * a ^ m) =
        2 * (((m + 1 : ℕ) : ℝ) * 2 ^ m * a ^ (m + 1 + 1) * n) := by ring
    rw [e]
    linarith
  have hbd : b ^ d ≤ 2 ^ d * a ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb0.le hba d
  have e : homogKernel g w - homogKernel g z =
      g (a • w) * (a ^ d - b ^ d) + (g (a • w) - g (b • z)) * b ^ d := by
    rw [homogKernel, homogKernel, ha, hb, inv_pow, inv_pow]
    ring
  rw [e, ← inv_pow, ← ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hb0 d)]
  have h1 : |g (a • w)| * |a ^ d - b ^ d| ≤ A * (2 * d * 2 ^ d * a ^ (d + 1) * n) :=
    mul_le_mul (hA _ (hmem w)) hpow (abs_nonneg _) hA0
  have h2 : |g (a • w) - g (b • z)| * b ^ d ≤ (D * (2 * a * n)) * (2 ^ d * a ^ d) :=
    mul_le_mul ((hlip (hmem w) (hmem z)).trans
      (mul_le_mul_of_nonneg_left (normalize_sub_le hw hz) hD0)) hbd (by positivity) (by positivity)
  have h3 : 0 ≤ (A + 1) * (n * a ^ (d + 1)) := by positivity
  have h4 : (D * (2 * a * n)) * (2 ^ d * a ^ d) = 2 * D * 2 ^ d * (n * a ^ (d + 1)) := by ring
  have h5 : A * (2 * d * 2 ^ d * a ^ (d + 1) * n) = A * (2 * d * 2 ^ d) * (n * a ^ (d + 1)) := by ring
  have h6 : (A + 2 * D * 2 ^ d + A * (2 * d * 2 ^ d) + 1) * n * a ^ (d + 1) =
      (A + 1) * (n * a ^ (d + 1)) + 2 * D * 2 ^ d * (n * a ^ (d + 1)) +
        A * (2 * d * 2 ^ d) * (n * a ^ (d + 1)) := by ring
  rw [h6]
  linarith

/-- The annulus `{a < |w| ≤ b}`. -/
@[expose] def annulus (d : ℕ) (a b : ℝ) : Set (Vec d) := {w | vecNorm w ∈ Ioc a b}

theorem measurableSet_annulus (a b : ℝ) : MeasurableSet (annulus d a b) :=
  continuous_vecNorm.measurable measurableSet_Ioc

theorem integral_inv_annulus (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun w : Vec d ↦ (vecNorm w ^ d)⁻¹) (annulus d a b) ∧
      ∫ w in annulus d a b, (vecNorm w ^ d)⁻¹ = newtonSphereArea d * Real.log (b / a) := by
  have := isProbabilityMeasure_sphereProb hd
  have h := integral_annulus hd (g := fun _ ↦ 1) continuous_const ha hab
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h
  exact h

/-- `∫_{a < |w| ≤ b} |w|^{-d-1} ≤ ω / a`. -/
theorem integral_inv_succ_annulus_le (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun w : Vec d ↦ (vecNorm w ^ (d + 1))⁻¹) (annulus d a b) ∧
      ∫ w in annulus d a b, (vecNorm w ^ (d + 1))⁻¹ ≤ newtonSphereArea d * a⁻¹ := by
  let h : ℝ → ℝ := (Ioc a b).indicator fun r ↦ (r ^ (d + 1))⁻¹
  have hr : (fun r : ℝ ↦ r ^ (d - 1) * h r) = (Ioc a b).indicator fun r ↦ r ^ (-2 : ℤ) := by
    funext r
    by_cases hr : r ∈ Ioc a b
    · have h0 : r ≠ 0 := (ha.trans hr.1).ne'
      simp only [h, indicator_of_mem hr]
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, zpow_neg, pow_succ, pow_succ]
      field_simp
    · simp only [h, indicator_of_notMem hr, mul_zero]
  have hne : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h ↦ (ha.trans_le h.1).false
  have hc : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℤ)) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_zpow (.inr hne))
  obtain ⟨hi, he⟩ := radial_vec hd h
  rw [hr] at hi he
  have hi' := hi.2 ((integrable_indicator_iff measurableSet_Ioc).2 hc).integrableOn
  rw [setIntegral_indicator measurableSet_Ioc, 
    inter_eq_right.2 (show Ioc a b ⊆ Ioi 0 from fun r hr ↦ ha.trans hr.1), ← intervalIntegral.integral_of_le hab, integral_zpow (.inr ⟨by norm_num, hne⟩)] at he
  have e : (fun x : Vec d ↦ h (vecNorm x)) =
      (annulus d a b).indicator fun w ↦ (vecNorm w ^ (d + 1))⁻¹ := rfl
  rw [e] at hi' he
  refine ⟨(integrable_indicator_iff (measurableSet_annulus a b)).1 hi', ?_⟩
  rw [← integral_indicator (measurableSet_annulus a b), he]
  refine mul_le_mul_of_nonneg_left ?_ (newton_sphereArea_pos hd).le
  have hb : 0 < b := ha.trans_le hab
  have : (0 : ℝ) < b⁻¹ := inv_pos.2 hb
  norm_num
  linarith

end QuenchedIntermittency.ShellQuadrupole
