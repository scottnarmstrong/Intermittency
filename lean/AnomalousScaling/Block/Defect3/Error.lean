module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Moments.Infrared
import AnomalousScaling.Root.Moments.Levels

/-!
# Decaying homogenization error above the cutoff

AZ sections/10-block.tex:119–129. The decay of the squared error is the same
scale calculation as in the infrared moment estimate of Section 7.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.Block

/-- The block error moment above the cutoff, with the decay profile used in
AZ (e.blk.moments). The same profile applies to both error indices. -/
theorem blk_exists_error_decay_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (s₀ : ℝ) (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C K A γ₀ : ℝ, 0 < C ∧ 0 < K ∧ 1 ≤ A ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → 16 * γ ≤ s₀ → A * γ ≤ 1 / 2 →
        ∀ (L : ℤ) (t : ℕ) (s : ℝ), s ∈ Set.Icc s₀ (1 / 4) →
          ∀ (x : Vec d) (r : ℝ), 2 ≤ r → r + 2 * d * t ≤ (A * γ)⁻¹ →
            eLpNorm (fun ω : ℤ → ShellField d ↦
              homogErrorS s 1 x (L + t) (coeffField M.nu L ω).toFun (Annealed.sigmaBar M L))
              (ENNReal.ofReal r) M.P.toMeasure ≤
              ENNReal.ofReal (C * Real.sqrt (r * γ) *
                ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ)) := by
  obtain ⟨Chom, A, γ₀, hChom, hA, hγ₀, hmom⟩ :=
    Root.rootMoment_infrared_sq d cstar hcstar
  obtain ⟨C, hC, hbound⟩ := hmom s₀ hs₀ hs₀'
  let cH := (2 * Chom * Real.log 3)⁻¹
  let K := (min s₀ cH * Real.log 3)⁻¹
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcH : 0 < cH := inv_pos.2 (by positivity)
  have hmin : 0 < min s₀ cH := lt_min hs₀ hcH
  have hK : 0 < K := inv_pos.2 (mul_pos hmin hlog)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨Real.sqrt C, K, A, γ₀, Real.sqrt_pos.2 hC0, hK, hA, hγ₀.1, ?_⟩
  intro γ M hM hrot hγ₀' hγs hγA L t s hs x r hr hrA
  let i : ℤ := L + t
  let E := fun ω : ℤ → ShellField d ↦
    homogErrorS s 1 x i (coeffField M.nu L ω).toFun (Annealed.sigmaBar M L)
  have hEs : 0 < s := hs₀.trans_le hs.1
  have hE0 ω : 0 ≤ E ω := homogErrorS_nonneg hEs ..
  have hEm : Measurable E :=
    Root.measurable_rootHomogError M (one_mem _) x i L hEs (Annealed.sigmaBar M L).2
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hr' : 1 ≤ r / 2 := by linarith only [hr]
  have hrA' : 2 * (r / 2 + d * t) ≤ (A * γ)⁻¹ := by
    linarith only [hrA]
  have h := hbound γ M hM hrot hγ₀' hγs hγA i t s hs 1 (one_mem _) x (r / 2) hr' hrA'
  dsimp only at h
  have hL : i - (t : ℤ) = L := by dsimp only [i]; omega
  rw [hL] at h
  let v : ℝ := (1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hdecay : (1 + (t : ℝ)) ^ 2 * (3 : ℝ) ^ (-2 * min s cH * t) ≤ v ^ 2 := by
    dsimp only [v]
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have hmono : min s₀ cH ≤ min s cH := min_le_min_right _ hs.1
    have hh := mul_le_mul_of_nonneg_right hmono
      (show 0 ≤ 2 * (t : ℝ) * Real.log 3 by positivity)
    dsimp only [K]
    simp only [div_inv_eq_mul]
    linarith only [hh, show Real.log 3 * (-2 * min s cH * (t : ℝ)) =
      -(min s cH * (2 * (t : ℝ) * Real.log 3)) by ring,
      show (-(t : ℝ)) * (min s₀ cH * Real.log 3) +
          (-(t : ℝ)) * (min s₀ cH * Real.log 3) =
        -(min s₀ cH * (2 * (t : ℝ) * Real.log 3)) by ring]
  let B : ℝ := Real.sqrt C * Real.sqrt (r * γ) * (v + Real.sqrt γ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBsq : B ^ 2 = C * r * γ * (v + Real.sqrt γ) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt hC0.le, Real.sq_sqrt (by positivity)]
    ring
  have hmul : ENNReal.ofReal (r / 2) * ENNReal.ofReal 2 = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ r / 2)]
    congr 1
    ring
  have hsq := eLpNorm_enorm_rpow (μ := M.P.toMeasure) (p := ENNReal.ofReal (r / 2)) E
    hEm.aestronglyMeasurable two_pos
  simp only [Real.enorm_of_nonneg (hE0 _), hmul, ENNReal.rpow_two] at hsq
  have hE2 : eLpNorm E (ENNReal.ofReal r) M.P.toMeasure ^ (2 : ℕ) ≤ ENNReal.ofReal B ^ (2 : ℕ) := by
    rw [← hsq, ← ENNReal.ofReal_pow hB, hBsq]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnon : 0 ≤ C * (r / 2) * γ := by positivity
    refine (mul_le_mul_of_nonneg_left (add_le_add hdecay (le_refl γ)) hnon).trans ?_
    have hγsq := Real.sq_sqrt hγ.le
    have hcross := mul_nonneg hv (Real.sqrt_nonneg γ)
    have hvγ : v ^ 2 + γ ≤ (v + Real.sqrt γ) ^ 2 := by nlinarith only [hγsq, hcross]
    exact mul_le_mul (show C * (r / 2) * γ ≤ C * r * γ by
      have hh := mul_nonneg hC0.le (mul_nonneg (show 0 ≤ r by positivity) hγ.le)
      nlinarith only [hh]) hvγ (by positivity) (by positivity)
  exact (ENNReal.strictMono_rpow_of_pos two_pos).le_iff_le.1
    (by simpa only [ENNReal.rpow_two] using hE2)

/-- The central cube one scale below the cutoff has the nondecaying weight
`υ_{-1} = 1` in AZ (e.blk.moments). -/
theorem blk_exists_bottom_error_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (s₀ : ℝ) (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C A γ₀ : ℝ, 0 < C ∧ 1 ≤ A ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → 16 * γ ≤ s₀ → A * γ ≤ 1 / 2 →
        ∀ (L : ℤ) (s : ℝ), s ∈ Set.Icc s₀ (1 / 4) →
          ∀ (x : Vec d) (r : ℝ), 2 ≤ r → r ≤ (A * γ)⁻¹ →
            eLpNorm (fun ω : ℤ → ShellField d ↦
              homogErrorS s 1 x (L - 1) (coeffField M.nu L ω).toFun (Annealed.sigmaBar M L))
              (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal (6 * C * Real.sqrt (r * γ)) := by
  obtain ⟨C, K, A, δ, hC, hK, hA, hδ, hmoment⟩ :=
    blk_exists_error_decay_moment d cstar hcstar s₀ hs₀ hs₀'
  refine ⟨C, A, min δ 1, hC, hA, lt_min hδ one_pos, ?_⟩
  intro γ M hM hrot hγ hg hAγ L s hs x r hr hrA
  have hspos := hs₀.trans_le hs.1
  let σ : ℝ := Annealed.sigmaBar M L
  let E (i : ℤ) (ω : ℤ → ShellField d) := homogErrorS s 1 x i (coeffField M.nu L ω).toFun σ
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hE := hmoment γ M hM hrot (hγ.trans (min_le_left _ _)) hg hAγ L 0 s hs x r hr
    (by simpa only [Nat.cast_zero, mul_zero, add_zero] using hrA)
  have hEn : eLpNorm (E L) (ENNReal.ofReal r) M.P.toMeasure ≤
      ENNReal.ofReal (2 * C * Real.sqrt (r * γ)) := by
    simp only [Nat.cast_zero, add_zero, neg_zero, zero_div,
      Real.exp_zero, one_mul] at hE
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    have hγ1 := Real.sqrt_le_one.2 (hγ.trans (min_le_right _ _))
    calc
      _ ≤ C * Real.sqrt (r * γ) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hγ1]) (by positivity)
      _ = _ := by ring
  have hEm : Measurable (E (L - 1)) :=
    Root.measurable_rootHomogError M (one_mem _) x (L - 1) L hspos hσ
  have hpt ω : ‖E (L - 1) ω‖ ≤ 3 * E L ω := by
    have ha : IsUniformlyElliptic (rotCube (1 : Mat d) x L) (coeffField M.nu L ω) := by
      rw [compare_rotCube_one]
      exact coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain x L).2.1
    have hz : (0 : Fin d → ℤ) ∈ cellIndex d (L - (1 : ℕ)) L :=
      AnomalousScaling.Proof.recurrence_zero_mem_cellIndex d _ _
    have hsub : E (L - 1) ω ≤ (3 : ℝ) ^ s * E L ω := by
      have hh := homogErrorS_subcube_le (one_mem _) ha hspos hσ 1 hz
      have hzero : (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = (0 : Vec d) := by
        ext i
        simp
      simpa only [hzero, Nat.cast_one, smul_zero, add_zero, mul_one] using hh
    rw [Real.norm_of_nonneg (show 0 ≤ E (L - 1) ω from homogErrorS_nonneg hspos ..)]
    refine hsub.trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ E L ω from homogErrorS_nonneg hspos ..))
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (hs.2.trans (by norm_num))).trans_eq (Real.rpow_one 3)
  refine (eLpNorm_mono_real hEm.aestronglyMeasurable hpt).trans ?_
  change eLpNorm ((3 : ℝ) • E L) (ENNReal.ofReal r) M.P.toMeasure ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    show (6 * C * Real.sqrt (r * γ)) = 3 * (2 * C * Real.sqrt (r * γ)) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact mul_le_mul_right hEn _

end AnomalousScaling.Block
