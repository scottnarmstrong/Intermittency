module

public import QuenchedIntermittency.Separation.Growth.Errors.Scales
public import QuenchedIntermittency.Separation.Background.Errors.Jbound
public import QuenchedIntermittency.Separation.CameronMartin.Shells
import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Prelim.Defs.Error
public import QuenchedIntermittency.Frozen.Defs.Separation_qigrowA_shiftSum

/-!
# Shifted coefficients and their centered errors

The prefix and full errors in the setting of Proposition 10.3
(`08-separation.tex:77–81`), using the same shell shifts as the
Cameron–Martin estimate.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The shift sum vanishes outside the support cube of its last shell. -/
theorem qigrowA_shiftSum_eq_zero {γ K : ℝ} {f : ShellField d} {I : Finset ℤ}
    {r₀ k₀ : ℤ} (hsupp : tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2))
    (hI : ∀ k ∈ I, k ≤ k₀) {x : Vec d} (hx : x ∉ cube (0 : Vec d) (k₀ + r₀ + 2)) :
    qigrowA_shiftSum γ f K I x = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  rw [qicm_shellShift_apply, ite_eq_left hk]
  suffices hf : f (((3 : ℝ) ^ k)⁻¹ • x) = 0 by rw [hf, smul_zero, smul_zero]
  by_contra hf
  have hy : (((3 : ℝ) ^ k)⁻¹ • x) ∈ cube (0 : Vec d) (r₀ + 2) :=
    hsupp (subset_tsupport (f := fun z ↦ f z) hf)
  rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (zpow_pos three_pos _)), inv_mul_lt_iff₀ (zpow_pos three_pos _),
    ← mul_div_assoc, ← zpow_add₀ three_ne_zero] at hy
  apply hx
  rw [mem_cube_iff_norm_sub_lt, sub_zero]
  exact hy.trans_le (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) (by have := hI k hk; omega)) two_pos.le)

variable [NeZero d]

/-- The prefix error `E_j(r)` at exponent `1/64`. -/
@[expose] noncomputable def qigrowA_prefixError (M : ABKModel d) (ω : ℤ → ShellField d)
    (m r : ℤ) (γ : ℝ) (f : ShellField d) (K : ℝ) (I : Finset ℤ) : ℝ :=
  homogErrorS (1 / 64) 1 0 r
    (fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K I x) (sigmaBar M r)

/-- The full error `e(r)`. The means of the random shells above scale `r`
and of the active shifts above `r` are subtracted on `□_r`. -/
@[expose] noncomputable def qigrowA_error (M : ABKModel d) (ω : ℤ → ShellField d)
    (m r : ℤ) (γ : ℝ) (f : ShellField d) (K : ℝ) (I : Finset ℤ) : ℝ :=
  homogErrorS (1 / 64) 1 0 r
    (fun x ↦ qibTilde M.nu ω m r x + qigrowA_shiftSum γ f K I x -
      volumeAverageMat (cube 0 r) (qigrowA_shiftSum γ f K (I.filter (r < ·)))) (sigmaBar M r)

/-- Without active shifts, `E₀(r)` is the centered error on the background event. -/
theorem qigrowA_prefixError_empty (M : ABKModel d) (ω : ℤ → ShellField d) (m r : ℤ)
    (γ : ℝ) (f : ShellField d) (K : ℝ) :
    qigrowA_prefixError M ω m r γ f K ∅ =
      homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) := by
  simp only [qigrowA_prefixError, qigrowA_shiftSum, Finset.sum_empty, add_zero]

/-- At scales above the last active shell there is no additional mean to subtract. -/
theorem qigrowA_error_eq_prefix (M : ABKModel d) (ω : ℤ → ShellField d)
    (m r : ℤ) (γ : ℝ) (f : ShellField d) (K : ℝ) (I : Finset ℤ)
    (hI : ∀ k ∈ I, k ≤ r) :
    qigrowA_error M ω m r γ f K I = qigrowA_prefixError M ω m r γ f K I := by
  have h : I.filter (r < ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ not_lt.mpr (hI k hk)
  have hmean : volumeAverageMat (cube (0 : Vec d) r) (qigrowA_shiftSum γ f K ∅) = 0 := by
    ext i j
    apply volumeAverage_eq_zero_of_integral_eq_zero
    simp only [qigrowA_shiftSum, Finset.sum_empty, Matrix.zero_apply, MeasureTheory.integral_zero]
  simp only [qigrowA_error, qigrowA_prefixError, h, hmean, sub_zero]

end QuenchedIntermittency.Separation
