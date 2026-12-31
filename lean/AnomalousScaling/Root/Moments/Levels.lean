module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Root.Moments.Response
import AnomalousScaling.Root.Moments.Maximum
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-! # Moments on one level of a rotated cube -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ} [NeZero d]

/-- The responses at a fixed cutoff are measurable on every rotated cube. -/
theorem measurable_rootCoarseJ (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l L : ℤ) (σ : ℝ) :
    Measurable fun ω ↦ coarseJ (rotCube R x l) (coeffField M.nu L ω).toFun σ := by
  refine measurable_coarseJ_of M.nu_pos (isOpenBoundedConvexDomain_rotCube hR x l)
    (rotCube_isDomain hR x l).2.2 (fun ω i j ↦ (continuous_coeffField M.nu L ω).matrix_elem i j)
    (coeffField_add_swap M.nu L) (fun y _ i j ↦ ?_) σ
  exact (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L)

/-- The literal cutoff error on a rotated cube is measurable. -/
theorem measurable_rootHomogError (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l L : ℤ) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) :
    Measurable fun ω ↦ homogErrorS s R x l (coeffField M.nu L ω).toFun σ := by
  refine measurable_homogErrorS_of M.nu_pos hR x l
    (fun ω i j ↦ (continuous_coeffField M.nu L ω).matrix_elem i j)
    (coeffField_add_swap M.nu L) (fun _ _ _ y _ i j ↦ ?_)
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos L ω (rotCube_isDomain hR x l).2.1) hs hσ
  exact (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L)

omit [NeZero d] in
private theorem rootCell_logb (i : ℤ) (n : ℕ) :
    Real.logb 3 (Nat.card (cellIndex d (i - (n : ℤ)) i)) = d * n := by
  rw [Nat.card_coe_set_eq, ncard_cellIndex_eq (by omega),
    descendantsAtScale_eq_descendantsAtDepth _ (by change i - (n : ℤ) ≤ i; omega)]
  have he : ((originCube d i).scale - (i - (n : ℤ))).toNat = n := by
    change (i - (i - (n : ℤ))).toNat = n
    omega
  rw [he, descendantsAtDepth_card, ← pow_mul]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact Nat.cast_mul _ _

/-- On the level at depth n, the maximum response obeys the factor q + d*n
from the cardinality 3^(d*n). This is the maximum bound at 07:255. -/
theorem rootCoarseJ_level_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C A Chom γ₀ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 8 ≤ Chom ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (i L : ℤ) (n : ℕ) (ε : ℝ), ε ∈ Set.Ioc 0 (1 / 2) → γ ≤ ε / A →
          (L : ℝ) ≤ (i : ℝ) - n - Chom * |Real.log ε| →
          ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (q : ℝ),
            1 ≤ q → q + d * n ≤ γ⁻¹ →
              eLpNorm (fun ω ↦ ⨆ z : cellIndex d (i - (n : ℤ)) i,
                ENNReal.ofReal (coarseJ (rotCube R
                  (x + (3 : ℝ) ^ (i - (n : ℤ)) • fun a ↦ ((z.1 a : ℤ) : ℝ)) (i - (n : ℤ)))
                  (coeffField M.nu L ω).toFun (Annealed.sigmaBar M L)))
                (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * (q + d * n) * ε * γ) := by
  obtain ⟨C, A, Chom, γ₀, hC, hA, hChom, hγ₀, hmoment⟩ := rootCoarseJ_moment d cstar hcstar
  refine ⟨3 * C, A, Chom, γ₀, by linarith only [hC], hA, hChom, hγ₀,
    fun γ M hM hrot hg i L n ε hε hγε hL R hR x q hq hqγ ↦ ?_⟩
  let l := i - (n : ℤ)
  let r : ℝ := q + d * n
  let := (finite_cellIndex_of_le (d := d) (k := l) (l := i) (by dsimp [l]; omega)).fintype
  let X (z : cellIndex d l i) (ω : Cutoff.ShellSeq d) : ℝ≥0∞ :=
    ENNReal.ofReal (coarseJ (rotCube R (x + (3 : ℝ) ^ l • fun a ↦ ((z.1 a : ℤ) : ℝ)) l)
      (coeffField M.nu L ω).toFun (Annealed.sigmaBar M L))
  have hqr : q ≤ r := le_add_of_nonneg_right (by positivity)
  have hlog : Real.logb 3 (Fintype.card (cellIndex d l i)) ≤ r := by
    rw [← Nat.card_eq_fintype_card, rootCell_logb i n]
    exact le_add_of_nonneg_left (zero_le_one.trans hq)
  have hm : ∀ z, Measurable (X z) :=
    fun z ↦ ENNReal.measurable_ofReal.comp (measurable_rootCoarseJ M hR _ _ _ _)
  have hl : (L : ℝ) ≤ (l : ℝ) - Chom * |Real.log ε| := by
    simpa only [l, Int.cast_sub, Int.cast_natCast] using hL
  change eLpNorm (fun ω ↦ ⨆ z, X z ω) (ENNReal.ofReal q) M.P.toMeasure ≤ _
  refine (rootMoment_iSup_le hq hqr hlog hm (K := ENNReal.ofReal (C * r * ε * γ)) fun z ↦ ?_).trans_eq ?_
  · exact hmoment γ M hM hrot hg l L ε hε hγε hl R hR _ r (hq.trans hqr) hqγ
  · rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp only [r]
    ring

/-- The maximum of the squared matching-cutoff errors at depth n, as used at 07:249. -/
theorem rootHomogError_level_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (i : ℤ) (n : ℕ) (s : ℝ), s ∈ Set.Icc (8 * γ) 1 →
          ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (q : ℝ),
            1 ≤ q → 2 * (q + d * n) ≤ (C * γ)⁻¹ →
              eLpNorm (fun ω ↦ ⨆ z : cellIndex d (i - (n : ℤ)) i,
                ENNReal.ofReal (homogErrorS s R (x + (3 : ℝ) ^ (i - (n : ℤ)) •
                  fun a ↦ ((z.1 a : ℤ) : ℝ)) (i - (n : ℤ))
                  (coeffField M.nu (i - (n : ℤ)) ω).toFun (Annealed.sigmaBar M (i - (n : ℤ)))) ^ 2)
                (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * s⁻¹ ^ 2 * (q + d * n) * γ) := by
  obtain ⟨A, γ₀, hA, hγ₀, hmoment⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  let C := 6 * A ^ 2
  have hAC : A ≤ C := by
    have h : 1 * A ≤ A * A := mul_le_mul_of_nonneg_right hA (zero_le_one.trans hA)
    dsimp only [C]
    nlinarith only [hA, h]
  refine ⟨C, γ₀, hA.trans hAC, hγ₀, fun γ M hM hrot hg i n s hs R hR x q hq hqγ ↦ ?_⟩
  let l := i - (n : ℤ)
  let r : ℝ := q + d * n
  let _ := (finite_cellIndex_of_le (d := d) (k := l) (l := i) (by dsimp only [l]; omega)).fintype
  let y (z : cellIndex d l i) := x + (3 : ℝ) ^ l • fun a ↦ ((z.1 a : ℤ) : ℝ)
  let E (z : cellIndex d l i) (ω : Cutoff.ShellSeq d) : ℝ :=
    homogErrorS s R (y z) l (coeffField M.nu l ω).toFun (Annealed.sigmaBar M l)
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hs0 : 0 < s := (by positivity : 0 < 8 * γ).trans_le hs.1
  have hqr : q ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 1 ≤ r := hq.trans hqr
  have hr2 : 1 ≤ 2 * r := by linarith only [hr]
  have hrγ : 2 * r ≤ (A * γ)⁻¹ := hqγ.trans
    (inv_anti₀ (mul_pos (zero_lt_one.trans_le hA) hγ) (mul_le_mul_of_nonneg_right hAC hγ.le))
  have hlog : Real.logb 3 (Fintype.card (cellIndex d l i)) ≤ r := by
    rw [← Nat.card_eq_fintype_card, rootCell_logb i n]
    exact le_add_of_nonneg_left (zero_le_one.trans hq)
  let K := A * s⁻¹ * Real.sqrt (2 * r * γ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hm (z : cellIndex d l i) : Measurable fun ω ↦ ENNReal.ofReal (E z ω) ^ 2 :=
    (ENNReal.measurable_ofReal.comp (measurable_rootHomogError M hR _ _ _ hs0
      (Provider.Orlicz.sigmaBar_pos M l))).pow_const _
  change eLpNorm (fun ω ↦ ⨆ z, ENNReal.ofReal (E z ω) ^ 2)
    (ENNReal.ofReal q) M.P.toMeasure ≤ _
  refine (rootMoment_iSup_le hq hqr hlog hm (K := ENNReal.ofReal K ^ 2) fun z ↦ ?_).trans_eq ?_
  · simpa only [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, Nat.cast_ofNat, E, K] using
      (hmoment γ M hM hrot hg l s hs R hR (y z)).2 (2 * r) hr2 hrγ
  · rw [← ENNReal.rpow_natCast _ 2, ENNReal.ofReal_rpow_of_nonneg hK (by norm_num),
      Real.rpow_natCast, ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp only [K, C]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring

end AnomalousScaling.Root
