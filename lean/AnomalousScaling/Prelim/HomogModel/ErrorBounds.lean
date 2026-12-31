module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Probability.TwoTermOrlicz
import AnomalousScaling.Prelim.HomogModel.Observables
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentSplitter
import Mathlib.Analysis.Complex.Exponential

/-! # Homogenization error tails and moments at the matching cutoff -/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal

namespace AnomalousScaling.Prelim

/-- A fixed inverse-scale exponential is bounded by the reciprocal of any term of the
exponential series. -/
theorem homog_exp_neg_inv_le {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (n : ℕ) :
    Real.exp (-(a * γ⁻¹)) ≤ (n.factorial : ℝ) * (a⁻¹ * γ) ^ n := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg]
  calc
    (Real.exp (a * γ⁻¹))⁻¹ ≤ ((a * γ⁻¹) ^ n / (n.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (a * γ⁻¹) (by positivity) n)
    _ = _ := by rw [inv_div, div_eq_mul_inv, ← inv_pow, mul_inv, inv_inv]

private theorem homogErrorMomentBound {A a γ s q : ℝ} (ha : 0 < a)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hq : 1 ≤ q)
    (hqγ : q ≤ γ⁻¹) :
    gammaTwoHalfMomentBound q (A * s⁻¹ * Real.sqrt γ) (Real.exp (-(a * γ⁻¹))) ≤
      (gammaMomentConst 2 * A + gammaMomentConst (1 / 2) * (6 * a⁻¹ ^ 3)) *
        (s⁻¹ * Real.sqrt (q * γ)) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hγq : γ ≤ q * γ := le_mul_of_one_le_left hγ.le hq
  have hr : γ ≤ s⁻¹ * Real.sqrt (q * γ) := calc
    γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith only [hγ.le, hγ1])
    _ ≤ Real.sqrt (q * γ) := Real.sqrt_le_sqrt hγq
    _ ≤ _ := le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_inv_iff₀.mpr ⟨hs, hs1⟩)
  have he := homog_exp_neg_inv_le ha hγ 3
  have hra : q ^ 2 * Real.exp (-(a * γ⁻¹)) ≤ 6 * a⁻¹ ^ 3 * γ := by
    calc
      _ ≤ γ⁻¹ ^ 2 * Real.exp (-(a * γ⁻¹)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqγ _) (Real.exp_pos _).le
      _ ≤ γ⁻¹ ^ 2 * ((3 : ℕ).factorial * (a⁻¹ * γ) ^ 3) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = _ := by norm_num; field_simp
  have hmain : gammaMomentConst 2 * Real.sqrt q * (A * s⁻¹ * Real.sqrt γ) =
      gammaMomentConst 2 * A * (s⁻¹ * Real.sqrt (q * γ)) := by
    rw [Real.sqrt_mul hq0]
    ring
  have hhalf := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
  unfold gammaTwoHalfMomentBound
  rw [hmain, mul_assoc (gammaMomentConst (1 / 2)), add_mul,
    mul_assoc (gammaMomentConst (1 / 2))]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hra.trans (mul_le_mul_of_nonneg_left hr (by positivity))) hhalf) _

/-- AZ Lemma `l.pre.homog`(a), error tail, and the error moment in (b), on any rotated cube.
The moment is stated using the nonnegative integral. The tail has measurable witnesses with
the two bounds of the source and an almost-sure domination of the literal error. -/
theorem homogErrorS_tail_and_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (m : ℤ) (s : ℝ), s ∈ Set.Icc (8 * γ) 1 →
          ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x : Vec d,
            (∃ Y Z : Cutoff.ShellSeq d → ℝ, Measurable Y ∧ Measurable Z ∧
              (∀ᵐ ω ∂M.P.toMeasure,
                homogErrorS s R x m (coeffField M.nu m ω).toFun (Annealed.sigmaBar M m) ≤
                  Y ω + Z ω) ∧
              IsBigOWith M.P.toMeasure (gammaSigma 2) Y (C * s⁻¹ * Real.sqrt γ) ∧
              IsBigOWith M.P.toMeasure (gammaSigma (1 / 2)) Z (Real.exp (-1 / (C * γ)))) ∧
            (∀ q : ℝ, 1 ≤ q → q ≤ (C * γ)⁻¹ →
              ∫⁻ ω, ENNReal.ofReal
                (homogErrorS s R x m (coeffField M.nu m ω).toFun (Annealed.sigmaBar M m)) ^ q
                ∂M.P.toMeasure ≤ ENNReal.ofReal (C * s⁻¹ * Real.sqrt (q * γ)) ^ q) := by
  obtain ⟨K, hK, hABK⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let A := K * cstar⁻¹
  let a := K⁻¹ * cstar ^ 3
  let B := gammaMomentConst 2 * A + gammaMomentConst (1 / 2) * (6 * a⁻¹ ^ 3)
  let C := max (max 1 A) (max a⁻¹ B)
  have hC : 1 ≤ C := (le_max_left 1 A).trans (le_max_left _ _)
  have hC0 := zero_lt_one.trans_le hC
  have hAC : A ≤ C := (le_max_right 1 A).trans (le_max_left _ _)
  have haC : a⁻¹ ≤ C := (le_max_left a⁻¹ B).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right a⁻¹ B).trans (le_max_right _ _)
  have ha : 0 < a := by dsimp only [a]; positivity
  let gate := K⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp only [gate]; positivity
  refine ⟨C, min (1 / 4) gate, hC, ⟨lt_min (by norm_num) hgate, min_le_left _ _⟩,
    fun γ M hM hrot hg m s hs R hR x ↦ ?_⟩
  obtain ⟨hγ, hcs, _⟩ := hM
  have hγ0 : 0 < γ := hγ ▸ M.shellPrefix.gamma_pos
  have hs0 : 0 < s := (mul_pos (by norm_num) hγ0).trans_le hs.1
  have hγ1 : γ ≤ 1 := hg.trans ((min_le_left _ _).trans (by norm_num))
  have hg' : M.gamma ≤ K⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hγ, hcs]
    exact hg.trans (min_le_right _ _)
  have hs' : s ∈ Set.Icc (8 * M.gamma) 1 := hγ.symm ▸ hs
  obtain ⟨T, hT, hframe⟩ := exists_homogFrameSample M hrot hR x
  have heq := ae_cutoffHomogenizationError_homogFrame M m ⟨s, hs0⟩ hT hframe
  have htail : Probability.IsTwoTermBigOWith (Cutoff.cutoffSampleLaw M).toMeasure
      (gammaSigma 2) (gammaSigma (1 / 2)) (Observable.cutoffHomogenizationError M m ⟨s, hs0⟩)
      (A * s⁻¹ * Real.sqrt γ) (Real.exp (-(a * γ⁻¹))) := by
    simpa only [hγ, hcs] using (hABK M hg').1 m s hs'
  constructor
  · obtain ⟨Y, Z, _, _, _, _, _, hY, hZ, hdom, hYt, hZt⟩ := htail
    refine ⟨Y ∘ T, Z ∘ T, hY.comp hT.measurable, hZ.comp hT.measurable, ?_,
      (homogFrame_isBigOWith_comp hT hY hYt).mono_scale ?_,
      (homogFrame_isBigOWith_comp hT hZ hZt).mono_scale ?_⟩
    · exact heq.mono fun ω hω ↦ hω ▸ hdom (T ω)
    · gcongr
    · rw [neg_div, one_div, mul_inv]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) haC) (by positivity)))
  · intro q hq hqC
    have hqγ : q ≤ γ⁻¹ := hqC.trans (inv_anti₀ hγ0 (le_mul_of_one_le_left hγ0.le hC))
    have hmajor := (homogErrorMomentBound ha hγ0 hγ1 hs0 hs.2 hq hqγ).trans
      (mul_le_mul_of_nonneg_right hBC (by positivity))
    have hm := lintegral_rpow_le_of_twoTerm_gammaTwoHalf hq
      (Observable.cutoffHomogenizationError_nonneg M m ⟨s, hs0⟩) htail
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hmajor
    have hmeas : Measurable (fun ω : Cutoff.CutoffSample d ↦
        ENNReal.ofReal (Observable.cutoffHomogenizationError M m ⟨s, hs0⟩ ω) ^ q) :=
      (ENNReal.measurable_ofReal.comp
        (Observable.measurable_cutoffHomogenizationError M m ⟨s, hs0⟩)).pow measurable_const
    rw [lintegral_congr_ae (heq.mono fun ω hω ↦ congrArg (fun r : ℝ ↦ ENNReal.ofReal r ^ q) hω.symm),
      hT.lintegral_comp hmeas]
    simpa only [mul_assoc] using hm

end AnomalousScaling.Prelim
