module

public import AnomalousScaling.FirstOrder.OneShell3.Fresh
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.LocalStability.Exact.Readout
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.B12.UpperFitMoments
import Algsuperdiff.Section4.Provider.Regularity.FractionalPoincare
import Algsuperdiff.Section4.Support.NormalizedL2
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The one-shell moments of Step 3

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:326-356`). The two
averages of `Ψ_{□_m}(j_k)` in the fresh identity differ by
`C 3^{γk} (1 + (k - L)) 3^{-(k - L)}` in `L^4`; the one-shell sizes over the cubes of the step,
summed with the weights of `𝖯`, are `C 3^{γk}` in `L^16`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (integral_normalizedVolumeMeasureOn)
open Algsuperdiff.Section4.Provider.Regularity (isProbabilityMeasure_normalizedVolumeMeasureOn)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg matrixOperatorNorm matrixOperatorNorm_nonneg
  vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm)
open AnomalousScaling.Fresh (oneShellMatrix)
open AnomalousScaling.TwoLevel (fitSlopeMeasure)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The cubes `z' + □_t`, `t ≤ m - 2`, lie in `□_m`. -/
private theorem os3_cube_subset {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) {t : ℤ} (ht : t ≤ m - 2) :
    cube (latticePt n i.1.2) t ⊆ cube (latticePt n (0 : Fin d → ℤ)) m := by
  obtain ⟨-, -, hz, hz'⟩ := osa_geometry hs i
  refine (compare_cube_mono _ ht).trans (foCube_subset_cube ?_)
  have h3 : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h' := norm_sub_le_norm_sub_add_norm_sub (latticePt n i.1.2) (latticePt n i.1.1)
    (latticePt n (0 : Fin d → ℤ))
  have h9 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    omega
  have h0 : (0 : ℝ) ≤ 3 ^ (m - 2) := zpow_nonneg zero_le_three _
  linarith only [hz, hz', h3, h', h9, h0]

omit [NeZero d] in
/-- A square-integrable function is integrable against the weight of the affine fit. -/
private theorem os3_integrable_fit {z : Vec d} {l : ℤ} {r : Fin d} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z l))) : Integrable f (fitSlopeMeasure z l r) := by
  let w (x : Vec d) := -LocalStability.readoutFlux z l (basisVec r) x r
  have hw : MemLp w 2 (volume.restrict (cube z l)) :=
    ((memLp_pi_iff.1 (LocalStability.memLp_readoutFlux z l (basisVec r)) r).restrict _).neg
  have hm := hw.aemeasurable.ennreal_ofReal
  rw [fitSlopeMeasure, integrable_withDensity_iff_integrable_smul₀' hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hw' : MemLp (fun x ↦ (ENNReal.ofReal (w x)).toReal) 2 (volume.restrict (cube z l)) := by
    refine hw.abs.mono' hm.ennreal_toReal.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : 0 ≤ w x
    · rw [ENNReal.toReal_ofReal hx, Real.norm_eq_abs, Pi.abs_apply]
    · rw [ENNReal.ofReal_eq_zero.2 (le_of_not_ge hx), ENNReal.toReal_zero, norm_zero]
      exact abs_nonneg (w x)
  exact hw'.integrable_mul hf

omit [NeZero d] in
private theorem os3_measurable_vecNorm {α : Type*} [MeasurableSpace α] {v : α → Vec d}
    (h : ∀ r, Measurable fun a ↦ v a r) : Measurable fun a ↦ vecNorm (v a) :=
  (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).norm.measurable.comp (Measurable.of_eval h)

omit [NeZero d] in
private theorem os3_vecNorm_le_sum (v : Vec d) : vecNorm v ≤ ∑ r, ‖v r‖ := by
  have h0 : 0 ≤ ∑ r, ‖v r‖ := Finset.sum_nonneg fun r _ ↦ norm_nonneg _
  change ‖WithLp.toLp 2 v‖ ≤ _
  rw [EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun r _ ↦ norm_nonneg _)).trans_eq
    (Real.sqrt_sq h0)

/-- The entries of `Ψ_U` are jointly measurable in the shell and the point. -/
private theorem os3_measurable_matrix {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (r c : Fin d) :
    Measurable fun p : ShellField d × Vec d ↦ oneShellMatrix hU p.1 p.2 r c := by
  have H := (AnomalousScaling.Fresh.measurable_uncurry_oneShellMatrix_apply hU r c).comp
    (measurable_swap (α := ShellField d) (β := Vec d))
  exact H

/-- The fresh fit of `(e.fo.fresh)`: the difference of the two averages of one shell. -/
theorem os3_fit_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (n L' L m : ℤ), n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m → ∀ (i : pairIndex d n L' L m) (k : ℤ),
      L ≤ k → ∀ e : Fin d, Measurable (fun j ↦ vecNorm (os3Fit i j e)) ∧
        eLpNorm (fun ω : ℤ → ShellField d ↦ vecNorm (os3Fit i (ω k) e)) 4 M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + ((k - L : ℤ) : ℝ)) *
            (3 : ℝ) ^ (-(k - L))) := by
  obtain ⟨C, hC, h⟩ := AnomalousScaling.TwoLevel.exists_psi2Norm_oneShell_childAverage_sub_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨d * (4 * C), by positivity, fun M γ cstar hM n L' L m hs i k hk e ↦ ?_⟩
  have hU := cube_isDomain (latticePt n (0 : Fin d → ℤ)) m
  let I := cube (latticePt n i.1.1) (L - 2)
  have hIW : I ⊆ cube (latticePt n i.1.1) L := compare_cube_mono _ (by omega)
  have hI0 : volume I ≠ 0 := (volume_cube_pos _ _).ne'
  have hIt : volume I ≠ ⊤ := (volume_cube_lt_top _ _).ne
  let μ (r : Fin d) := fitSlopeMeasure (latticePt n i.1.2) L' r
  let ν := normalizedVolumeMeasureOn I
  have : ∀ r, IsProbabilityMeasure (μ r) := fun r ↦
    AnomalousScaling.TwoLevel.isProbabilityMeasure_fitSlopeMeasure _ _ r
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedVolumeMeasureOn (volume_cube_pos _ _) hIt
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIt
  let G (r : Fin d) (j : ShellField d) (x : Vec d) := oneShellMatrix hU j x r e
  have hF : ∀ j r, os3Fit i j e r = (∫ x, G r j x ∂μ r) - ∫ x, G r j x ∂ν := fun j r ↦ by
    rw [show ∫ x, G r j x ∂ν = volumeAverage I (G r j) from
      integral_normalizedVolumeMeasureOn I (G r j)]
    rfl
  have hG : ∀ r, Measurable fun p : ShellField d × Vec d ↦ G r p.1 p.2 := fun r ↦
    os3_measurable_matrix hU r e
  have hm : ∀ r, Measurable fun j ↦ os3Fit i j e r := fun r ↦ by
    simp only [hF]
    exact ((hG r).stronglyMeasurable.integral_prod_right' (ν := μ r)).measurable.sub
      ((hG r).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hmv : Measurable fun j ↦ vecNorm (os3Fit i j e) := os3_measurable_vecNorm hm
  refine ⟨hmv, ?_⟩
  set B : ℝ := C * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L))
    with hB
  have hk0 : (0 : ℝ) ≤ ((k - L : ℤ) : ℝ) := Int.cast_nonneg (by omega)
  have hB0 : 0 ≤ B := by positivity
  have hP : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have h1 : ∀ r, eLpNorm (fun ω : ℤ → ShellField d ↦ os3Fit i (ω k) e r) 4 M.P.toMeasure ≤
      ENNReal.ofReal (4 * B) := fun r ↦ by
    have hS : ∀ j, MemLp (G r j) 2 (volume.restrict (cube (latticePt n i.1.2) L')) := fun j ↦
      (AnomalousScaling.Fresh.memLp_oneShellMatrix hU j r e).mono_measure
        (Measure.restrict_mono ((osa_sub₁ hs i).trans (osa_sub₂ hs i)) le_rfl)
    have hSI : ∀ j, MemLp (G r j) 2 (volume.restrict I) := fun j ↦
      (AnomalousScaling.Fresh.memLp_oneShellMatrix hU j r e).mono_measure
        (Measure.restrict_mono (hIW.trans (osa_sub₂ hs i)) le_rfl)
    have hν : ∀ᵐ x ∂ν, x ∈ cube (latticePt n i.1.1) L := by
      rw [show ν = normalizedVolumeMeasureOn I from rfl, normalizedVolumeMeasureOn_def]
      exact Measure.smul_absolutelyContinuous.ae_le
        ((ae_restrict_mem (cube_isDomain _ (L - 2)).1.measurableSet).mono hIW)
    have h2 := h M γ cstar hM (latticePt n (0 : Fin d → ℤ)) (latticePt n i.1.1) m L k hk
      (osa_sub₂ hs i) r e (μ r) ν
      ((AnomalousScaling.TwoLevel.ae_mem_cube_fitSlopeMeasure _ _ r).mono (osa_sub₁ hs i)) hν
      (fun j ↦ os3_integrable_fit (hS j))
      (fun j ↦ ((hSI j).integrable one_le_two).smul_measure (ENNReal.inv_ne_top.2 hI0))
    have e1 : (fun ω : ℤ → ShellField d ↦ os3Fit i (ω k) e r) =
        fun ω ↦ (∫ x, G r (ω k) x ∂μ r) - ∫ x, G r (ω k) x ∂ν := funext fun ω ↦ hF (ω k) r
    have hmP : AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ os3Fit i (ω k) e r)
        M.P.toMeasure := by
      have H := (hm r).comp hP
      exact H.aestronglyMeasurable
    have e2 : eLpNorm (fun ω : ℤ → ShellField d ↦ os3Fit i (ω k) e r) 4 M.P.toMeasure =
        eLpNorm' (fun ω : ℤ → ShellField d ↦ os3Fit i (ω k) e r) 4 M.P.toMeasure := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmP]
      norm_num
    rw [e2, e1]
    refine (AnomalousScaling.SubGaussian.eLpNorm'_le_psi2Norm (by norm_num)).trans ?_
    refine (mul_le_mul_right h2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, ← hB]
    congr 1
    ring
  have h3 : ∀ ω : ℤ → ShellField d, ‖vecNorm (os3Fit i (ω k) e)‖ ≤
      ∑ r, ‖os3Fit i (ω k) e r‖ := fun ω ↦ by
    rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
    exact os3_vecNorm_le_sum _
  have hvP : AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ vecNorm (os3Fit i (ω k) e))
      M.P.toMeasure := by
    have H := hmv.comp hP
    exact H.aestronglyMeasurable
  refine (eLpNorm_mono_ae_real (g := fun ω : ℤ → ShellField d ↦ ∑ r, ‖os3Fit i (ω k) e r‖)
    hvP (Filter.Eventually.of_forall h3)).trans ?_
  rw [show (fun ω : ℤ → ShellField d ↦ ∑ r, ‖os3Fit i (ω k) e r‖) =
    ∑ r, fun ω : ℤ → ShellField d ↦ ‖os3Fit i (ω k) e r‖ from by
      funext ω; rw [Finset.sum_apply]]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  have hmP : ∀ r, AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ os3Fit i (ω k) e r)
      M.P.toMeasure := fun r ↦ by
    have H := (hm r).comp hP
    exact H.aestronglyMeasurable
  refine (Finset.sum_le_sum fun r _ ↦ (eLpNorm_norm _ (hmP r)).trans_le (h1 r)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hB]
  congr 1
  ring

/-- The `L^16` size of `Ψ_U(j_k) e_s` over a subcube. -/
private theorem os3_size_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b : Vec d) (m : ℤ) (z : Vec d) (t : ℤ), cube z t ⊆ cube b m → ∀ (k : ℤ) (s : Fin d),
      Measurable (fun j ↦ os3Size (cube_isDomain b m) (cube z t) j s) ∧
        eLpNorm (fun ω : ℤ → ShellField d ↦ os3Size (cube_isDomain b m) (cube z t) (ω k) s) 16
          M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ))) := by
  obtain ⟨C, hC, h⟩ := AnomalousScaling.Fresh.exists_psi2Norm_oneShellMatrix_le d
  refine ⟨8 * C, by positivity, fun M γ cstar hM b m z t hsub k s ↦ ?_⟩
  have hU := cube_isDomain b m
  let I := cube z t
  have hI0 : volume I ≠ 0 := (volume_cube_pos _ _).ne'
  have hIt : volume I ≠ ⊤ := (volume_cube_lt_top _ _).ne
  let ν := normalizedVolumeMeasureOn I
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedVolumeMeasureOn (volume_cube_pos _ _) hIt
  let f (j : ShellField d) (x : Vec d) := vecNorm (matVecMul (oneShellMatrix hU j x) (basisVec s))
  have hf : Measurable fun p : ShellField d × Vec d ↦ f p.1 p.2 := by
    refine os3_measurable_vecNorm fun r ↦ ?_
    simp only [matVecMul]
    exact Finset.measurable_fun_sum _ fun c _ ↦ (os3_measurable_matrix hU r c).mul_const _
  have hfj : ∀ j, MemLp (f j) 2 (volume.restrict I) := fun j ↦ by
    have hr : ∀ r, MemLp (fun x ↦ matVecMul (oneShellMatrix hU j x) (basisVec s) r) 2
        (volume.restrict I) := fun r ↦ by
      simp only [matVecMul]
      exact memLp_finsetSum _ fun c _ ↦
        ((AnomalousScaling.Fresh.memLp_oneShellMatrix hU j r c).mono_measure
          (Measure.restrict_mono hsub le_rfl)).mul_const _
    refine (memLp_finsetSum Finset.univ fun r _ ↦ (hr r).norm).mono'
      (hf.comp measurable_prodMk_left).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f j x from vecNorm_nonneg _)]
    exact os3_vecNorm_le_sum _
  have hfν : ∀ j, MemLp (f j) 2 ν := fun j ↦
    (hfj j).smul_measure (ENNReal.inv_ne_top.2 hI0)
  have hsize : ∀ j, os3Size hU I j s = (eLpNorm (f j) 2 ν).toReal := fun j ↦
    normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn (volume_cube_pos _ _) hIt (hfj j)
  have hm : Measurable fun j ↦ os3Size hU I j s := by
    change Measurable fun j ↦ Real.sqrt ((volume I).toReal⁻¹ * ∫ x in I, f j x ^ 2)
    have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIt
    exact (((hf.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict I)).measurable.const_mul _).sqrt
  refine ⟨hm, ?_⟩
  set B : ℝ≥0∞ := ENNReal.ofReal (8 * C * (3 : ℝ) ^ (γ * (k : ℝ))) with hB
  have hP : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hpt : ∀ x ∈ I, ∫⁻ ω : ℤ → ShellField d, ‖f (ω k) x‖ₑ ^ (16 : ℝ) ∂M.P.toMeasure ≤
      B ^ (16 : ℝ) := fun x hx ↦ by
    have hfm : AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ f (ω k) x) M.P.toMeasure :=
      (hf.comp (hP.prodMk measurable_const)).aestronglyMeasurable
    have hle : ∀ ω : ℤ → ShellField d, ‖f (ω k) x‖ ≤
        ‖matrixOperatorNorm (oneShellMatrix hU (ω k) x)‖ := fun ω ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ f (ω k) x from vecNorm_nonneg _),
        Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
        (mul_le_of_le_one_right (matrixOperatorNorm_nonneg _) ?_)
      refine (os3_vecNorm_le_sum _).trans_eq ?_
      rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [basisVec, hr]) (by simp)]
      simp [basisVec]
    have h1 : eLpNorm' (fun ω : ℤ → ShellField d ↦ f (ω k) x) 16 M.P.toMeasure ≤ B := by
      refine (eLpNorm'_mono_ae (by norm_num) (Filter.Eventually.of_forall hle)).trans ?_
      refine (AnomalousScaling.SubGaussian.eLpNorm'_le_psi2Norm (by norm_num)).trans ?_
      refine (mul_le_mul_right (h M γ cstar hM k m b x (hsub hx)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), hB, show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 16 by norm_num)
    rwa [eLpNorm'_eq_lintegral_enorm, one_div, ENNReal.rpow_inv_rpow (by norm_num)] at h2
  have hω : ∀ ω : ℤ → ShellField d, ‖os3Size hU I (ω k) s‖ₑ ^ (16 : ℝ) ≤
      ∫⁻ x, ‖f (ω k) x‖ₑ ^ (16 : ℝ) ∂ν := fun ω ↦ by
    have h1 : ‖os3Size hU I (ω k) s‖ₑ ≤ eLpNorm (f (ω k)) 16 ν := by
      rw [Real.enorm_of_nonneg (os3Size_nonneg ..), hsize]
      exact ENNReal.ofReal_toReal_le.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 16 by norm_num)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := f (ω k)) (by norm_num) (by norm_num)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
      ENNReal.rpow_inv_rpow (by norm_num)] at h2
    exact h2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (show AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ os3Size hU I (ω k) s) M.P.toMeasure
      from (hm.comp hP).aestronglyMeasurable), ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_inv_le_iff (by norm_num)]
  refine (lintegral_mono hω).trans ?_
  have hswap : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ‖f (p.1 k) p.2‖ₑ ^ (16 : ℝ) :=
    ((hf.comp ((hP.comp measurable_fst).prodMk measurable_snd)).enorm).pow_const _
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  have hae : ∀ᵐ x ∂ν, x ∈ I := by
    rw [show ν = normalizedVolumeMeasureOn I from rfl, normalizedVolumeMeasureOn_def]
    exact Measure.smul_absolutelyContinuous.ae_le
      (ae_restrict_mem (cube_isDomain z t).1.measurableSet)
  refine (lintegral_mono_ae (hae.mono hpt)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The one-shell part of `σ̄_L 𝖯` is `C 3^{γk}` in `L^16`. -/
theorem os3_grad_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (n L' L m : ℤ), n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m → ∀ (i : pairIndex d n L' L m) (h j : ℕ),
      1 ≤ h → m - L' = (j + 1) * h → ∀ k : ℤ, Measurable (os3Grad i h) ∧
        eLpNorm (fun ω : ℤ → ShellField d ↦ os3Grad i h (ω k)) 16 M.P.toMeasure ≤
          ENNReal.ofReal (C * (j + 3) * (3 : ℝ) ^ (γ * (k : ℝ))) := by
  obtain ⟨C, hC, H⟩ := os3_size_moment d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨d * C, by positivity, fun M γ cstar hM n L' L m hs i h j hh hm k ↦ ?_⟩
  have hP : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let hV := cube_isDomain (latticePt n (0 : Fin d → ℤ)) m
  have hI : cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (compare_cube_mono _ (by omega)).trans (osa_sub₂ hs i)
  have hT : ∀ t ∈ Finset.Ioc L' (m - 2), cube (latticePt n i.1.2) t ⊆
      cube (latticePt n (0 : Fin d → ℤ)) m := fun t ht ↦
    os3_cube_subset hs i (Finset.mem_Ioc.1 ht).2
  have h1 := fun s ↦ H M γ cstar hM _ m _ (L - 2) hI k s
  have h2 := fun s ↦ H M γ cstar hM _ m _ m (Set.Subset.refl
    (cube (latticePt n (0 : Fin d → ℤ)) m)) k s
  have h3 := fun s t ht ↦ H M γ cstar hM _ m _ t (hT t ht) k s
  have hmT : ∀ s, Measurable fun J ↦
      ∑ t ∈ Finset.Ioc L' (m - 2), os3Size hV (cube (latticePt n i.1.2) t) J s := fun s ↦
    Finset.measurable_fun_sum _ fun t ht ↦ (h3 s t ht).1
  have hmeas : Measurable (os3Grad i h) :=
    Finset.measurable_fun_sum _ fun s _ ↦ (h1 s).1.add (((h2 s).1.add (hmT s)).const_mul _)
  refine ⟨hmeas, ?_⟩
  set B : ℝ := C * (3 : ℝ) ^ (γ * (k : ℝ)) with hB
  have hB0 : 0 ≤ B := by positivity
  let X (U : Set (Vec d)) (s : Fin d) (ω : ℤ → ShellField d) := os3Size hV U (ω k) s
  have hsum : ∀ s, eLpNorm (∑ t ∈ Finset.Ioc L' (m - 2), X (cube (latticePt n i.1.2) t) s) 16
      M.P.toMeasure ≤ ENNReal.ofReal (((j + 1) * h : ℕ) * B) := fun s ↦ by
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun t ht ↦ (h3 s t ht).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    refine mul_le_mul_left (Nat.cast_le.2 ?_) _
    rw [Int.card_Ioc]
    have : ((j : ℤ) + 1) * h = (((j + 1) * h : ℕ) : ℤ) := by push_cast; ring
    omega
  have hcol : ∀ s, eLpNorm (X (cube (latticePt n i.1.1) (L - 2)) s + (h : ℝ)⁻¹ •
      (X (cube (latticePt n (0 : Fin d → ℤ)) m) s +
        ∑ t ∈ Finset.Ioc L' (m - 2), X (cube (latticePt n i.1.2) t) s)) 16 M.P.toMeasure ≤
      ENNReal.ofReal ((j + 3) * B) := fun s ↦ by
    have a2 : AEStronglyMeasurable (X (cube (latticePt n (0 : Fin d → ℤ)) m) s) M.P.toMeasure :=
      ((h2 s).1.comp hP).aestronglyMeasurable
    have a3 : AEStronglyMeasurable
        (∑ t ∈ Finset.Ioc L' (m - 2), X (cube (latticePt n i.1.2) t) s) M.P.toMeasure :=
      Finset.aestronglyMeasurable_sum _ fun t ht ↦ ((h3 s t ht).1.comp hP).aestronglyMeasurable
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    refine (add_le_add (h1 s).2 (mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add (h2 s).2 (hsum s))) _)).trans ?_
    have hh0 : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
    rw [← ENNReal.ofReal_add hB0 (by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hh0.le), ← ENNReal.ofReal_add hB0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (h : ℝ)⁻¹ * (B + (((j + 1) * h : ℕ) : ℝ) * B) ≤ ((j : ℝ) + 2) * B := by
      rw [inv_mul_le_iff₀ hh0]
      have h6 : B ≤ h * B := le_mul_of_one_le_left hB0 (Nat.one_le_cast.2 hh)
      push_cast
      linarith only [h6]
    linarith only [h5]
  have e : (fun ω : ℤ → ShellField d ↦ os3Grad i h (ω k)) =
      ∑ s : Fin d, (X (cube (latticePt n i.1.1) (L - 2)) s + (h : ℝ)⁻¹ •
        (X (cube (latticePt n (0 : Fin d → ℤ)) m) s +
          ∑ t ∈ Finset.Ioc L' (m - 2), X (cube (latticePt n i.1.2) t) s)) := by
    funext ω
    simp only [os3Grad, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, X]
  rw [e]
  refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum fun s _ ↦ hcol s).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hB]
  congr 1
  ring

/-- `‖(1 + Σ_copies s + a Σ g)²‖_{L^8} ≤ (1 + 3A + 2aB)²` for three independent copies. -/
theorem os3_sq_moment {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {s g : α → ℝ} (hs : Measurable s) (hg : Measurable g) {a A B : ℝ} (ha : 0 ≤ a)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : eLpNorm s 16 ν ≤ ENNReal.ofReal A)
    (hB : eLpNorm g 16 ν ≤ ENNReal.ofReal B) :
    eLpNorm (fun p : α × α × α ↦
        (1 + (s p.1 + s p.2.1 + s p.2.2) + a * (g p.1 + g p.2.1)) ^ 2) 8 (ν.prod (ν.prod ν)) ≤
      ENNReal.ofReal ((1 + 3 * A + 2 * a * B) ^ 2) := by
  set Q := ν.prod (ν.prod ν) with hQ
  have h1 : MeasurePreserving (fun p : α × α × α ↦ p.1) Q ν := measurePreserving_fst
  have h2 : MeasurePreserving (fun p : α × α × α ↦ p.2.1) Q ν :=
    measurePreserving_fst.comp (measurePreserving_snd (μ := ν) (ν := ν.prod ν))
  have h3 : MeasurePreserving (fun p : α × α × α ↦ p.2.2) Q ν :=
    measurePreserving_snd.comp (measurePreserving_snd (μ := ν) (ν := ν.prod ν))
  have hc : ∀ (f : α → ℝ), Measurable f → ∀ π : α × α × α → α, MeasurePreserving π Q ν →
      eLpNorm (f ∘ π) 16 Q = eLpNorm f 16 ν := fun f hf π hπ ↦
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hπ
  have m1 : ∀ (f : α → ℝ), Measurable f → ∀ π : α × α × α → α, MeasurePreserving π Q ν →
      AEStronglyMeasurable (f ∘ π) Q := fun f hf π hπ ↦
    (hf.comp hπ.measurable).aestronglyMeasurable
  set S := s ∘ (fun p : α × α × α ↦ p.1) + s ∘ (fun p ↦ p.2.1) + s ∘ (fun p ↦ p.2.2) with hS
  set G := g ∘ (fun p : α × α × α ↦ p.1) + g ∘ (fun p ↦ p.2.1) with hG
  have mS : AEStronglyMeasurable S Q := ((m1 s hs _ h1).add (m1 s hs _ h2)).add (m1 s hs _ h3)
  have mG : AEStronglyMeasurable G Q := (m1 g hg _ h1).add (m1 g hg _ h2)
  have nS : eLpNorm S 16 Q ≤ ENNReal.ofReal (3 * A) := by
    refine (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans ?_)
    rw [hc s hs _ h1, hc s hs _ h2, hc s hs _ h3]
    refine (add_le_add (add_le_add hA hA) hA).trans_eq ?_
    rw [← ENNReal.ofReal_add hA0 hA0, ← ENNReal.ofReal_add (by positivity) hA0]
    congr 1
    ring
  have nG : eLpNorm G 16 Q ≤ ENNReal.ofReal (2 * B) := by
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [hc g hg _ h1, hc g hg _ h2]
    refine (add_le_add hB hB).trans_eq ?_
    rw [← ENNReal.ofReal_add hB0 hB0, two_mul]
  set F := (fun _ : α × α × α ↦ (1 : ℝ)) + S + a • G with hF
  have mF : AEStronglyMeasurable F Q :=
    (aestronglyMeasurable_const.add mS).add (mG.const_smul a)
  have nF : eLpNorm F 16 Q ≤ ENNReal.ofReal (1 + 3 * A + 2 * a * B) := by
    refine (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans ?_)
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne Q), measure_univ, ENNReal.one_rpow, mul_one,
      eLpNorm_const_smul, Real.enorm_of_nonneg ha, enorm_one]
    refine (add_le_add (add_le_add le_rfl nS) (mul_le_mul_right nG _)).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have e : (fun p : α × α × α ↦
      (1 + (s p.1 + s p.2.1 + s p.2.2) + a * (g p.1 + g p.2.1)) ^ 2) =
        fun p ↦ ‖F p‖ ^ (2 : ℝ) := by
    funext p
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rfl
  rw [e, eLpNorm_norm_rpow F mF (by norm_num : (0 : ℝ) < 2),
    show (8 : ℝ≥0∞) * ENNReal.ofReal 2 = 16 by rw [ENNReal.ofReal_ofNat]; norm_num,
    ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' nF 2

end AnomalousScaling.FirstOrder
