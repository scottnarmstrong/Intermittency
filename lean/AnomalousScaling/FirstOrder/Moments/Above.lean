module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.FirstOrder.Moments.Error
import AnomalousScaling.FirstOrder.Moments.Family
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.TwoLevel.Defs.ShellBand
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The errors of a cube below the cutoff

The case `l ≤ L''` of part (a) of Lemma `l.fo.moments` (`sections/13-first-order.tex:244-245`):
on `Q = x + □_l`, `a_{L''} = a_l + (k_{L''} - k_l)`. Centring the shells on `Q` is a constant
antisymmetric change of the field, and Lemma `l.pre.perturb`(b) bounds the error by the one of
`a_l` and by the size of the shells of the scales in `(l, L'']`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.BadEvents
  (frozen_matrixDerivativeNorm_eq frozen_matrixSecondDerivativeNorm_eq)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The size `‖k_{L''} - k_l‖_(l)` on `x + □_l` in terms of the sizes of the shells. -/
private theorem foSkewSize_le (ν : ℝ) (ω : ℤ → ShellField d) {l L'' : ℤ} (hl : l ≤ L'')
    (x : Vec d) (σ : ℝ) :
    skewSize σ l (cube x l) (fun y ↦ coeffField ν L'' ω y - coeffField ν l ω y) ≤
      ∑ k ∈ Finset.Ioc l L'', ENNReal.ofReal (2 * (3 : ℝ) ^ (l - k)) *
        (ENNReal.ofReal σ⁻¹ * Root.shellSize 0 k (cube x l) (ω k)) := by
  have hK : (fun y ↦ coeffField ν L'' ω y - coeffField ν l ω y) =
      TwoLevel.shellBand ω l L'' := by
    funext y
    rw [TwoLevel.coeffField_eq_add_shellBand ν ω l L'' y, add_sub_cancel_left]
  rw [hK]
  set I := Finset.Ioc l L'' with hI
  obtain ⟨J, hJI, hKs⟩ : ∃ J ⊆ I, TwoLevel.shellBand ω l L'' = fun y ↦ ∑ k ∈ J, ω k y := by
    rcases TwoLevel.shellBand_eq_sum ω hl with ⟨-, h⟩ | h
    · exact ⟨I, subset_rfl, funext h⟩
    · exact ⟨∅, Finset.empty_subset _, funext fun y ↦ by rw [h, Finset.sum_empty]⟩
  have hD : ∀ z : Vec d, HasFDerivAt (TwoLevel.shellBand ω l L'')
      (∑ k ∈ J, ShellField.deriv (ω k) z) z := fun z ↦ by
    rw [hKs]
    exact HasFDerivAt.fun_sum fun k _ ↦ (ω k).hasFDerivAt z
  have hD2 : ∀ z : Vec d, HasFDerivAt (fderiv ℝ (TwoLevel.shellBand ω l L''))
      (∑ k ∈ J, ShellField.secondDeriv (ω k) z) z := fun z ↦ by
    rw [show fderiv ℝ (TwoLevel.shellBand ω l L'') = fun z ↦ ∑ k ∈ J, ShellField.deriv (ω k) z
      from funext fun z ↦ (hD z).fderiv]
    exact HasFDerivAt.fun_sum fun k _ ↦ (ω k).deriv_hasFDerivAt z
  set S : ℤ → ℝ≥0∞ := fun k ↦ ⨆ y ∈ cube x l, ENNReal.ofReal (Root.shellWeight k (ω k) y) with hS
  have hSsize : ∀ k, Root.shellSize 0 k (cube x l) (ω k) = S k := fun k ↦ by
    rw [Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hQm : MeasurableSet (cube x l) :=
    (compare_cube_domain x l).1.isOpen.measurableSet
  have h3 : ∀ k : ℤ, (0 : ℝ) < (3 : ℝ) ^ k := fun k ↦ zpow_pos three_pos _
  have hw : ∀ (k : ℤ) (y : Vec d),
      (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
          Root.shellWeight k (ω k) y ∧
        (3 : ℝ) ^ (2 * k) *
          ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
          Root.shellWeight k (ω k) y := fun k y ↦ by
    have h0 := matrixOperatorNorm_nonneg (ω k y)
    have h1 := mul_nonneg (h3 k).le
      (ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (ω k) y))
    have h2 := mul_nonneg (h3 (2 * k)).le
      (ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω k) y))
    unfold Root.shellWeight
    constructor <;> linarith only [h0, h1, h2]
  have hterm : ∀ (k : ℤ) (y : Vec d), y ∈ cube x l → ∀ (t v : ℝ), 0 ≤ t →
      t * v ≤ Root.shellWeight k (ω k) y → ENNReal.ofReal v ≤ ENNReal.ofReal t⁻¹ * S k ∨ t = 0 := by
    intro k y hy t v ht htv
    rcases ht.eq_or_lt with h0 | h0
    · exact Or.inr h0.symm
    refine Or.inl ?_
    have hv : v ≤ t⁻¹ * Root.shellWeight k (ω k) y := (le_inv_mul_iff₀ h0).2 htv
    refine (ENNReal.ofReal_le_ofReal hv).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 ht)]
    exact mul_le_mul' le_rfl
      (le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal (Root.shellWeight k (ω k) y)) y hy)
  have hess1 : essSup (fun y ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (TwoLevel.shellBand ω l L'') y))) (volume.restrict (cube x l)) ≤
        ∑ k ∈ J, ENNReal.ofReal ((3 : ℝ) ^ k)⁻¹ * S k := by
    refine essSup_le_of_ae_le _ ((ae_restrict_mem hQm).mono fun y hy ↦ ?_)
    beta_reduce
    rw [(hD y).fderiv, frozen_matrixDerivativeNorm_eq]
    refine (ENNReal.ofReal_le_ofReal (Finset.le_sum_of_subadditive ShellField.matrixDerivativeNorm
      Provider.Stream.matrixDerivativeNorm_zero_le
      ShellField.matrixDerivativeNorm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ShellField.matrixDerivativeNorm_nonneg _]
    exact Finset.sum_le_sum fun k _ ↦
      (hterm k y hy _ _ (h3 k).le (hw k y).1).resolve_right (h3 k).ne'
  have hess2 : essSup (fun y ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ (TwoLevel.shellBand ω l L'')) y))) (volume.restrict (cube x l)) ≤
        ∑ k ∈ J, ENNReal.ofReal ((3 : ℝ) ^ (2 * k))⁻¹ * S k := by
    refine essSup_le_of_ae_le _ ((ae_restrict_mem hQm).mono fun y hy ↦ ?_)
    beta_reduce
    rw [(hD2 y).fderiv, frozen_matrixSecondDerivativeNorm_eq]
    refine (ENNReal.ofReal_le_ofReal (Finset.le_sum_of_subadditive
      ShellField.matrixSecondDerivativeNorm Provider.Stream.matrixSecondDerivativeNorm_zero_le
      ShellField.matrixSecondDerivativeNorm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ShellField.matrixSecondDerivativeNorm_nonneg _]
    exact Finset.sum_le_sum fun k _ ↦
      (hterm k y hy _ _ (h3 (2 * k)).le (hw k y).2).resolve_right (h3 (2 * k)).ne'
  rw [skewSize]
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hess1)
    (mul_le_mul' le_rfl hess2))).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (Finset.sum_le_sum_of_subset hJI)
  rw [hSsize, ← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ l)),
    ← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ (2 * l))), ← ENNReal.ofReal_mul (h3 l).le,
    ← ENNReal.ofReal_mul (h3 (2 * l)).le, ← add_mul,
    ← ENNReal.ofReal_add (mul_nonneg (h3 l).le (inv_nonneg.2 (h3 k).le))
      (mul_nonneg (h3 (2 * l)).le (inv_nonneg.2 (h3 (2 * k)).le)),
    mul_left_comm]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hlk : l < k := (Finset.mem_Ioc.1 (hJI hk)).1
  have e1 : (3 : ℝ) ^ l * ((3 : ℝ) ^ k)⁻¹ = (3 : ℝ) ^ (l - k) := by
    rw [zpow_sub₀ three_ne_zero, div_eq_mul_inv]
  have e2 : (3 : ℝ) ^ (2 * l) * ((3 : ℝ) ^ (2 * k))⁻¹ = (3 : ℝ) ^ (2 * (l - k)) := by
    rw [mul_sub, zpow_sub₀ three_ne_zero, div_eq_mul_inv]
  have e3 : (3 : ℝ) ^ (2 * (l - k)) ≤ (3 : ℝ) ^ (l - k) :=
    zpow_le_zpow_right₀ (by norm_num) (by lia)
  rw [e1, e2]
  linarith only [e3]

private theorem foGeom_le (l L'' : ℤ) :
    ∑ k ∈ Finset.Ioc l L'', (3 : ℝ) ^ (l - k) ≤ 1 / 2 := by
  have hinj : Set.InjOn (fun k : ℤ ↦ (k - l - 1).toNat) (Finset.Ioc l L'') := by
    intro a ha b hb hab
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha hb hab
    lia
  have h := (hasSum_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
    (3 : ℝ)⁻¹
  have heq : ∀ k ∈ Finset.Ioc l L'', (3 : ℝ) ^ (l - k) =
      (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ (k - l - 1).toNat := fun k hk ↦ by
    have hk' := (Finset.mem_Ioc.1 hk).1
    rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    lia
  rw [Finset.sum_congr rfl heq,
    ← Finset.sum_image (f := fun n ↦ (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ n) hinj]
  refine (sum_le_hasSum _ (fun n _ ↦ by positivity) h).trans_eq ?_
  norm_num

/-- `‖W^n‖_{L^q} = ‖W‖_{L^{nq}}^n`, as a bound. -/
private theorem foPow_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ≥0∞} (hW : Measurable W) {q τ : ℝ} (hq : 0 < q)
    (hτ : 0 ≤ τ) (h : eLpNorm W (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal τ) {n : ℕ}
    (hn : n ≠ 0) (hn3 : n ≤ 3) :
    eLpNorm (fun ω ↦ W ω ^ n) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (τ ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have heq : (fun ω ↦ W ω ^ n) = fun ω ↦ ‖W ω‖ₑ ^ (n : ℝ) := by
    funext ω
    rw [enorm_eq_self, ENNReal.rpow_natCast]
  rw [heq, eLpNorm_enorm_rpow _ hW.aestronglyMeasurable hn0, ← ENNReal.ofReal_mul hq.le,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow hτ]
  refine pow_le_pow_left' ((eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal ?_)).trans h) n
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn3) hq.le

/-- **`13:244-245`**: the moments of `ε(x + □_l; a_{L''})` with the comparator `σ̄_{L'}` for
`l ≤ L''`, from the comparison of `σ̄_{L'}` with `σ̄_l` and the smallness of the shells. -/
theorem foAbove_eLpNorm_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Cin : ℝ) (hCin : 0 < Cin) (s : ℝ) (hs : 0 < s) (hs32 : s ≤ 1 / 32) :
    ∃ C Ch γ₀ : ℝ, 0 < C ∧ 1 ≤ Ch ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (L' L'' l : ℤ) (x : Vec d), l ≤ L'' →
          ∀ ϑ : ℝ, |sigmaBar M L' / sigmaBar M l - 1| ≤ ϑ → ϑ ≤ 1 / 4 →
            ϑ ≤ Cin * Real.sqrt γ →
          (∀ k ∈ Finset.Ioc l L'', ∀ (S : Set (Vec d)) (j : ShellField d),
            ENNReal.ofReal (sigmaBar M L')⁻¹ * Root.shellSize 0 k S j ≤
              ENNReal.ofReal (Cin * Real.sqrt γ) * Root.shellSize M.gamma k S j) →
          ∀ q : ℝ, 1 ≤ q → q ≤ (Ch * γ)⁻¹ →
            eLpNorm (fun ω ↦
                foError s (sigmaBar M L') x l (coeffField M.nu L'' ω).toFun)
              (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨Ce, γe, hCe, hγe, hmatch⟩ := foMatching_eLpNorm_le d cstar hcstar
  obtain ⟨Cs, hCs, hshell⟩ := Root.eLpNorm_shellSize_le
  obtain ⟨Cp, hCp, hpert⟩ := LocalStability.exists_homogErrorS_add_smooth_skew_le d hd
  set C₁ := Real.sqrt 5 * (Ce * s⁻¹ * 2) + 2 * Cin + 3 * Cin * Cs with hC₁
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  have hCs0 : 0 < Cs := zero_lt_one.trans_le hCs
  have hC₁0 : 0 < C₁ := by positivity
  set C₂ := Cp * s⁻¹ * (C₁ + 2 * C₁ ^ 2 + C₁ ^ 3) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₂, 3 * Ce, min γe (s / 8), hC₂0, by linarith only [hCe],
    lt_min hγe (by positivity),
    fun γ M hM hrot hγ L' L'' l x hl ϑ hϑ hϑ4 hϑC hsh q hq hqγ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  simp only [le_min_iff] at hγ
  obtain ⟨hγe', hγs⟩ := hγ
  set μ := M.P.toMeasure
  set σ := sigmaBar M L' with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M L').2
  have hσl : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqγ1 : q * γ ≤ 1 := by
    have h1 : q * γ ≤ (3 * Ce * γ)⁻¹ * γ := mul_le_mul_of_nonneg_right hqγ hγ0.le
    have h2 : (3 * Ce * γ)⁻¹ * γ = (3 * Ce)⁻¹ := by
      rw [mul_inv, inv_mul_cancel_right₀ hγ0.ne']
    exact h1.trans (h2.le.trans (inv_le_one_of_one_le₀ (by linarith only [hCe])))
  have h3q : 3 * q ≤ (Ce * γ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hqγ zero_le_three).trans_eq ?_
    rw [mul_assoc, mul_inv, mul_inv_cancel_left₀ three_ne_zero]
  set r := Real.sqrt (q * γ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hqγ1
  have hγr : Real.sqrt γ ≤ r := Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ0.le hq)
  have h3qγ : Real.sqrt (3 * q * γ) ≤ 2 * r := by
    rw [mul_assoc, Real.sqrt_mul zero_le_three]
    refine mul_le_mul_of_nonneg_right ?_ hr0
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  have hell : ∀ (ω : ℤ → ShellField d) (m : ℤ),
      IsUniformlyElliptic (cube x l) (coeffField M.nu m ω).toFun := fun ω m ↦
    coeffField_isUniformlyElliptic M.nu_pos m ω
      (compare_cube_domain x l).1.isBoundedDomain.isBounded
  have hq3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 * q) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hq])
  -- the error of `a_l`
  set E : (ℤ → ShellField d) → ℝ := fun ω ↦
    homogErrorS s 1 x l (coeffField M.nu l ω).toFun σ with hE
  have hEm : Measurable E := foMeasurable_homogErrorS M l x l hs hσ
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω ↦ homogErrorS_nonneg hs ..
  have hEnorm : eLpNorm (fun ω ↦ ENNReal.ofReal (E ω)) (ENNReal.ofReal (3 * q)) μ ≤
      ENNReal.ofReal ((Real.sqrt 5 * (Ce * s⁻¹ * 2) + 2 * Cin) * r) := by
    set F : (ℤ → ShellField d) → ℝ := fun ω ↦
      homogErrorS s 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l) with hF
    have hFm : Measurable F := foMeasurable_homogErrorS M l x l hs hσl
    have hF0 : ∀ ω, 0 ≤ F ω := fun ω ↦ homogErrorS_nonneg hs ..
    have hFnorm : eLpNorm F (ENNReal.ofReal (3 * q)) μ ≤
        ENNReal.ofReal (Ce * s⁻¹ * Real.sqrt (3 * q * γ)) :=
      hmatch γ M hM hrot hγe' l x s (by linarith only [hγs]) (by linarith only [hs32])
        (3 * q) (by linarith only [hq]) h3q
    have hpt : ∀ ω, E ω ≤ Real.sqrt 5 * F ω + 2 * ϑ := fun ω ↦
      foHomogErrorS_comparator_le (hell ω l) hs hσl hσ hϑ hϑ4
    have hϑ0 : 0 ≤ ϑ := (abs_nonneg _).trans hϑ
    have h1 : eLpNorm (fun ω ↦ ENNReal.ofReal (E ω)) (ENNReal.ofReal (3 * q)) μ ≤
        eLpNorm ((fun ω ↦ Real.sqrt 5 * F ω) + fun _ ↦ 2 * ϑ) (ENNReal.ofReal (3 * q)) μ := by
      refine eLpNorm_mono_enorm hEm.ennreal_ofReal.aestronglyMeasurable fun ω ↦ ?_
      rw [enorm_eq_self, Pi.add_apply, Real.enorm_of_nonneg
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hF0 ω)) (by linarith only [hϑ0]))]
      exact ENNReal.ofReal_le_ofReal (hpt ω)
    refine h1.trans ((eLpNorm_add_le hq3).trans ?_)
    have h2 : eLpNorm (fun ω ↦ Real.sqrt 5 * F ω) (ENNReal.ofReal (3 * q)) μ ≤
        ENNReal.ofReal (Real.sqrt 5 * (Ce * s⁻¹ * (2 * r))) := by
      rw [show (fun ω ↦ Real.sqrt 5 * F ω) = Real.sqrt 5 • F from rfl, eLpNorm_const_smul,
        Real.enorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact mul_le_mul' le_rfl (hFnorm.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h3qγ (mul_nonneg hCe0.le (inv_nonneg.2 hs.le)))))
    have h3 : eLpNorm (fun _ : ℤ → ShellField d ↦ 2 * ϑ) (ENNReal.ofReal (3 * q)) μ ≤
        ENNReal.ofReal (2 * Cin * r) := by
      rw [eLpNorm_const _ (zero_lt_one.trans_le hq3).ne' (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg (by linarith only [hϑ0])]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hγr hCin.le
      linarith only [this, hϑC]
    refine (add_le_add h2 h3).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg
      (mul_nonneg hCe0.le (inv_nonneg.2 hs.le)) (mul_nonneg zero_le_two hr0)))
      (mul_nonneg (mul_nonneg zero_le_two hCin.le) hr0)]
    congr 1
    ring
  -- the shells above `l`
  set I := Finset.Ioc l L'' with hI
  set c : ℤ → ℝ := fun k ↦ 2 * (3 : ℝ) ^ (l - k) * (Cin * Real.sqrt γ) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  set Z : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
    Root.shellSize M.gamma k (cube x l) (ω k) with hZ
  have hZm : ∀ k, Measurable (Z k) := fun k ↦
    (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  set B : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∑ k ∈ I, ENNReal.ofReal (c k) * Z k ω with hB
  have hBm : Measurable B := Finset.measurable_fun_sum _ fun k _ ↦ (hZm k).const_mul _
  have hZnorm : ∀ k ∈ I, eLpNorm (Z k) (ENNReal.ofReal (3 * q)) μ ≤
      ENNReal.ofReal (Cs * (3 * Real.sqrt q)) := by
    intro k hk
    have hlk : l ≤ k := (Finset.mem_Ioc.1 hk).1.le
    have hsub : cube x l ⊆ ⋃ _ : Fin 1, closure (cube x k) := by
      rw [Set.iUnion_const]
      refine Set.Subset.trans ?_ subset_closure
      refine Set.vadd_set_mono fun u hu ↦ ?_
      rw [mem_openCubeSet_originCube_iff] at hu ⊢
      intro i
      have h := zpow_le_zpow_right₀ (a := (3 : ℝ)) (by norm_num) hlk
      constructor <;> linarith only [(hu i).1, (hu i).2, h]
    refine (hshell d M k (cube x l) 1 (fun _ ↦ x) hsub (3 * q)
      (by linarith only [hq])).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hCs0.le
    have h1 : Real.sqrt (3 * q) ≤ 2 * Real.sqrt q := by
      rw [Real.sqrt_mul zero_le_three]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    have h2 : Real.sqrt (Real.log (1 + (1 : ℕ))) ≤ Real.sqrt q := by
      refine Real.sqrt_le_sqrt (le_trans ?_ hq)
      have h := Real.log_le_sub_one_of_pos (x := 2) two_pos
      norm_num
      linarith only [h]
    linarith only [h1, h2]
  have hBnorm : eLpNorm B (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal (3 * Cin * Cs * r) := by
    have h1 : B = ∑ k ∈ I, fun ω ↦ ENNReal.ofReal (c k) * Z k ω := by
      funext ω
      rw [Finset.sum_apply]
    rw [h1]
    refine (eLpNorm_sum_le hq3).trans ?_
    have h2 : ∀ k ∈ I, eLpNorm (fun ω ↦ ENNReal.ofReal (c k) * Z k ω)
        (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal (c k * (Cs * (3 * Real.sqrt q))) := by
      intro k hk
      have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
        (f := fun ω ↦ ENNReal.ofReal (c k) * Z k ω) (g := Z k) (c := (c k).toNNReal) (μ := μ)
        ((hZm k).const_mul _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ le_of_eq rfl) (ENNReal.ofReal (3 * q))
      rw [ENNReal.ofReal_mul (hc0 k)]
      exact h.trans (mul_le_mul' le_rfl (hZnorm k hk))
    refine (Finset.sum_le_sum h2).trans ?_
    have h3 : ∀ k, 0 ≤ c k * (Cs * (3 * Real.sqrt q)) := fun k ↦
      mul_nonneg (hc0 k) (by positivity)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h3 k]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrq : Real.sqrt γ * Real.sqrt q = r := by
      rw [hr, Real.sqrt_mul hq0.le, mul_comm]
    have hsum : ∑ k ∈ I, c k * (Cs * (3 * Real.sqrt q)) =
        (6 * Cin * Cs * r) * ∑ k ∈ I, (3 : ℝ) ^ (l - k) := by
      rw [Finset.mul_sum, ← hrq]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hc]
        ring
    rw [hsum]
    refine (mul_le_mul_of_nonneg_left (foGeom_le l L'') (by positivity)).trans_eq ?_
    ring
  set W : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (E ω) + B ω with hW
  have hWm : Measurable W := hEm.ennreal_ofReal.add hBm
  have hWnorm : eLpNorm W (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal (C₁ * r) := by
    refine (eLpNorm_add_le (f := fun ω ↦ ENNReal.ofReal (E ω)) hq3).trans
      ((add_le_add hEnorm hBnorm).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hr0) (mul_nonneg (by positivity) hr0)]
    congr 1
    ring
  -- the perturbation bound
  have hpoint : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (foError s σ x l (coeffField M.nu L'' ω).toFun) ≤
        ENNReal.ofReal (Cp * s⁻¹) * (W ω + ENNReal.ofReal 2 * W ω ^ 2 + W ω ^ 3) := by
    have hBfin : ∀ᵐ ω ∂μ, B ω ≠ ∞ := by
      have h : eLpNorm B (ENNReal.ofReal (3 * q)) μ < ∞ :=
        hBnorm.trans_lt ENNReal.ofReal_lt_top
      have h1 : eLpNorm B 1 μ < ∞ :=
        (eLpNorm_le_eLpNorm_of_exponent_le hq3).trans_lt h
      rw [eLpNorm_one_eq_lintegral_enorm hBm.aestronglyMeasurable] at h1
      simp only [enorm_eq_self] at h1
      exact (ae_lt_top hBm h1.ne).mono fun ω h ↦ h.ne
    filter_upwards [hBfin] with ω hBω
    set a'' : CoeffField d := (coeffField M.nu L'' ω).toFun with ha''
    set al : CoeffField d := (coeffField M.nu l ω).toFun with hal
    set K : Vec d → Mat d := fun y ↦ coeffField M.nu L'' ω y - coeffField M.nu l ω y with hK
    obtain ⟨hdom, -, hfin, -⟩ := compare_cube_domain x l
    have hKs : IsSkewW2Infty (cube x l) K :=
      Root.rootNear_isSkewW2Infty M.nu L'' l ω hdom.convex hdom.isBoundedDomain.isBounded
    have : IsFiniteMeasure (volume.restrict (cube x l)) := isFiniteMeasure_restrict.2 hfin
    set H : Mat d := volumeAverageMat (cube x l) K with hH
    have hHskew : matTranspose H = -H := by
      ext i j
      change (volume (cube x l)).toReal⁻¹ * ∫ y in cube x l, K y j i =
        -((volume (cube x l)).toReal⁻¹ * ∫ y in cube x l, K y i j)
      rw [← mul_neg, ← integral_neg]
      refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
      have h1 := coeffField_add_swap M.nu L'' ω y i j
      have h2 := coeffField_add_swap M.nu l ω y i j
      change coeffField M.nu L'' ω y j i - coeffField M.nu l ω y j i =
        -(coeffField M.nu L'' ω y i j - coeffField M.nu l ω y i j)
      linarith only [h1, h2]
    have ha''H : IsUniformlyElliptic (cube x l) (fun y ↦ a'' y - H) := by
      have h := (hell ω L'').add_constant_skew (H := -H) (by
        change -matTranspose H = - -H
        rw [hHskew])
      simpa only [← sub_eq_add_neg] using h
    have hfield : (fun y ↦ a'' y - H) = fun y ↦ al y + (K y - H) := by
      funext y
      simp only [hK, ha'', hal]
      abel
    have h1 := foError_le hs σ x l a'' hHskew
    rw [hfield] at h1
    have h2 := hpert x l s σ hs hs32 hσ al K (hell ω l) hKs (hfield ▸ ha''H)
    set B₀ := (skewSize σ l (cube x l) K).toReal with hB₀
    have hskew : skewSize σ l (cube x l) K ≤ B ω := by
      refine (foSkewSize_le M.nu ω hl x σ).trans
        (Finset.sum_le_sum fun k hk ↦ ?_)
      refine (mul_le_mul' le_rfl (hsh k hk (cube x l) (ω k))).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hB₀le : ENNReal.ofReal B₀ ≤ B ω :=
      ENNReal.ofReal_toReal_le.trans hskew
    have hV : ENNReal.ofReal (E ω + B₀) ≤ W ω := by
      rw [ENNReal.ofReal_add (hE0 ω) ENNReal.toReal_nonneg]
      exact add_le_add le_rfl hB₀le
    have hWtop : W ω ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hBω⟩
    set V := E ω + B₀ with hVdef
    have hV0 : 0 ≤ V := add_nonneg (hE0 ω) ENNReal.toReal_nonneg
    have h3 : foError s σ x l a'' ≤ Cp * s⁻¹ * (V + 2 * V ^ 2 + V ^ 3) := by
      refine (h1.trans h2).trans_eq ?_
      change Cp * s⁻¹ * (1 + E ω + B₀) ^ 2 * (E ω + B₀) = _
      rw [hVdef]
      ring
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hCp.le (inv_nonneg.2 hs.le)),
      ENNReal.ofReal_add (add_nonneg hV0 (mul_nonneg zero_le_two (pow_nonneg hV0 2)))
        (pow_nonneg hV0 3),
      ENNReal.ofReal_add hV0 (mul_nonneg zero_le_two (pow_nonneg hV0 2)),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow hV0, ENNReal.ofReal_pow hV0]
    gcongr
  -- conclusion
  have hm : Measurable fun ω ↦ foError s σ x l (coeffField M.nu L'' ω).toFun :=
    measurable_foError M.nu_pos
      (fun ω i j ↦ (continuous_coeffField M.nu L'' ω).matrix_elem i j)
      (fun ω y i j ↦ coeffField_add_swap M.nu L'' ω y i j)
      (fun y i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L''))
      (fun ω ↦ hell ω L'') hs hσ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  set τ := C₁ * r with hτ
  have hτ0 : 0 ≤ τ := mul_nonneg hC₁0.le hr0
  have hpow : ∀ n : ℕ, n ≠ 0 → n ≤ 3 →
      eLpNorm (fun ω ↦ W ω ^ n) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (τ ^ n) :=
    fun n hn hn3 ↦ foPow_eLpNorm_le hWm hq0 hτ0 hWnorm hn hn3
  have hsum : eLpNorm (fun ω ↦ W ω + ENNReal.ofReal 2 * W ω ^ 2 + W ω ^ 3)
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (τ + 2 * τ ^ 2 + τ ^ 3) := by
    have h1 := hpow 1 one_ne_zero (by norm_num)
    simp only [pow_one] at h1
    have h2 := hpow 2 two_ne_zero (by norm_num)
    have h3 := hpow 3 three_ne_zero le_rfl
    have h2' : eLpNorm (fun ω ↦ ENNReal.ofReal 2 * W ω ^ 2) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (2 * τ ^ 2) := by
      have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
        (f := fun ω ↦ ENNReal.ofReal 2 * W ω ^ 2) (g := fun ω ↦ W ω ^ 2) (c := (2 : ℝ).toNNReal)
        (μ := μ) ((hWm.pow_const 2).const_mul _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ le_of_eq rfl) (ENNReal.ofReal q)
      rw [ENNReal.ofReal_mul zero_le_two]
      exact h.trans (mul_le_mul' le_rfl h2)
    refine (eLpNorm_add_le (f := fun ω ↦ W ω + ENNReal.ofReal 2 * W ω ^ 2) hq1).trans
      ((add_le_add ((eLpNorm_add_le (f := W) hq1).trans (add_le_add h1 h2')) h3).trans_eq ?_)
    rw [← ENNReal.ofReal_add hτ0 (by positivity),
      ← ENNReal.ofReal_add (by positivity) (pow_nonneg hτ0 3)]
  have hfinal : eLpNorm (fun ω ↦ foError s σ x l (coeffField M.nu L'' ω).toFun)
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (Cp * s⁻¹) *
        eLpNorm (fun ω ↦ W ω + ENNReal.ofReal 2 * W ω ^ 2 + W ω ^ 3) (ENNReal.ofReal q) μ := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := (Cp * s⁻¹).toNNReal)
      hm.aestronglyMeasurable ?_ _
    filter_upwards [hpoint] with ω h
    rw [Real.enorm_of_nonneg (foError_nonneg hs ..), enorm_eq_self]
    exact h
  refine hfinal.trans ((mul_le_mul' le_rfl hsum).trans ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg hCp.le (inv_nonneg.2 hs.le))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : τ ^ 2 ≤ C₁ ^ 2 * r := by
    rw [hτ, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hr0 hr1 two_ne_zero) (sq_nonneg _)
  have h3 : τ ^ 3 ≤ C₁ ^ 3 * r := by
    rw [hτ, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hr0 hr1 three_ne_zero)
      (pow_nonneg hC₁0.le _)
  have h : τ + 2 * τ ^ 2 + τ ^ 3 ≤ (C₁ + 2 * C₁ ^ 2 + C₁ ^ 3) * r := by
    linear_combination 2 * h2 + h3 + hτ
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hCp.le (inv_nonneg.2 hs.le))).trans_eq ?_
  rw [hC₂]
  ring

end AnomalousScaling.FirstOrder
