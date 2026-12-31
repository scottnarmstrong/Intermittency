module

public import SpontaneousStochasticity.Twoform.Complexification
public import SpontaneousStochasticity.Interfaces.Twoform
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # The real positive square root via complex functional calculus -/

public section

namespace SpontaneousStochasticity.Twoform

open ContinuousLinearMap Interfaces.Twoform
open scoped ENNReal lp ComplexConjugate

variable {ι : Type*}

local notation "Cr" => ℓ²(ι, ℝ)
local notation "Cc" => ℓ²(ι, ℂ)

private theorem twoform_inner_ofReal (x y : Cr) :
    inner ℂ (twoform_lpOfReal x) (twoform_lpOfReal y) = (inner ℝ x y : ℂ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change _ = Complex.ofRealCLM (∑' i, inner ℝ (x i) (y i))
  rw [Complex.ofRealCLM.map_tsum (lp.summable_inner x y)]
  apply tsum_congr
  intro i
  simp only [twoform_lpOfReal_apply, RCLike.inner_apply, Complex.conj_ofReal, conj_trivial,
    Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_comm]

private theorem twoform_inner_complex_blocks (a b x y : Cr) :
    inner ℂ (twoform_lpOfReal a + Complex.I • twoform_lpOfReal b)
        (twoform_lpOfReal x + Complex.I • twoform_lpOfReal y) =
      (inner ℝ a x : ℂ) + (inner ℝ b y : ℂ) +
        Complex.I * ((inner ℝ a y : ℂ) - (inner ℝ b x : ℂ)) := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    twoform_inner_ofReal, Complex.conj_I]
  calc
    _ = (inner ℝ a x : ℂ) + (-Complex.I * Complex.I) * (inner ℝ b y : ℂ) +
        Complex.I * ((inner ℝ a y : ℂ) - (inner ℝ b x : ℂ)) := by ring
    _ = _ := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private theorem twoform_inner_complexify (T : Cr →L[ℝ] Cr) (z w : Cc) :
    inner ℂ (twoform_complexify T z) w =
      (inner ℝ (T (twoform_lpRe z)) (twoform_lpRe w) : ℂ) +
      (inner ℝ (T (twoform_lpIm z)) (twoform_lpIm w) : ℂ) +
      Complex.I * ((inner ℝ (T (twoform_lpRe z)) (twoform_lpIm w) : ℂ) -
        (inner ℝ (T (twoform_lpIm z)) (twoform_lpRe w) : ℂ)) := by
  calc
    _ = inner ℂ (twoform_lpOfReal (T (twoform_lpRe z)) +
        Complex.I • twoform_lpOfReal (T (twoform_lpIm z)))
        (twoform_lpOfReal (twoform_lpRe w) + Complex.I • twoform_lpOfReal (twoform_lpIm w)) := by
      rw [twoform_complexify_apply, twoform_lpOfReal_add_mul_I]
    _ = _ := twoform_inner_complex_blocks _ _ _ _

private theorem twoform_complexify_positive (T : Cr →L[ℝ] Cr) (hT : T.IsPositive) :
    (twoform_complexify T).IsPositive := by
  apply ContinuousLinearMap.isPositive_def.2
  constructor
  · intro z w
    change inner ℂ (twoform_complexify T z) w = inner ℂ z (twoform_complexify T w)
    rw [← inner_conj_symm z (twoform_complexify T w), twoform_inner_complexify, twoform_inner_complexify]
    simp only [map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hs (x y : Cr) : inner ℝ (T x) y = inner ℝ (T y) x :=
      (hT.inner_left_eq_inner_right x y).trans (real_inner_comm (T y) x)
    rw [hs (twoform_lpRe w) (twoform_lpRe z), hs (twoform_lpIm w) (twoform_lpIm z),
      hs (twoform_lpRe w) (twoform_lpIm z), hs (twoform_lpIm w) (twoform_lpRe z)]
    ring
  · intro z
    change 0 ≤ (inner ℂ (twoform_complexify T z) z).re
    rw [twoform_inner_complexify]
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.sub_im, sub_self, zero_mul, mul_zero, sub_zero, add_zero]
      using add_nonneg (hT.inner_nonneg_left (twoform_lpRe z)) (hT.inner_nonneg_left (twoform_lpIm z))

private noncomputable def twoform_lpConj : Cc →SL[starRingEnd ℂ] Cc :=
  let A : Cc →ₛₗ[starRingEnd ℂ] Cc :=
    { toFun := fun z => ⟨fun i => conj (z i),
        (lp.memℓp z).mono' fun i => by rw [Complex.norm_conj]⟩
      map_add' := fun z w => lp.ext (funext fun i => map_add (starRingEnd ℂ) (z i) (w i))
      map_smul' := fun c z => lp.ext (funext fun i => map_mul (starRingEnd ℂ) c (z i)) }
  A.mkContinuous 1 fun z => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i => by
      change ‖conj (z i)‖ ≤ ‖z i‖
      rw [Complex.norm_conj]

private theorem twoform_lpConj_apply (z : Cc) (i : ι) :
    twoform_lpConj z i = conj (z i) := rfl

private theorem twoform_lpConj_invol (z : Cc) : twoform_lpConj (twoform_lpConj z) = z :=
  lp.ext (funext fun i => by simp only [twoform_lpConj_apply, starRingEnd_self_apply])

private theorem twoform_lpConj_ofReal (x : Cr) :
    twoform_lpConj (twoform_lpOfReal x) = twoform_lpOfReal x :=
  lp.ext (funext fun i => by simp only [twoform_lpConj_apply, twoform_lpOfReal_apply, Complex.conj_ofReal])

private theorem twoform_inner_lpConj (z w : Cc) :
    inner ℂ (twoform_lpConj z) (twoform_lpConj w) = conj (inner ℂ z w) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change _ = Complex.conjCLE.toContinuousLinearMap (∑' i, inner ℂ (z i) (w i))
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum (lp.summable_inner z w)]
  apply tsum_congr
  intro i
  simp only [twoform_lpConj_apply, RCLike.inner_apply, starRingEnd_self_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul]

private noncomputable def twoform_conjOperator (T : Cc →L[ℂ] Cc) : Cc →L[ℂ] Cc :=
  twoform_lpConj.comp (T.comp twoform_lpConj)

private theorem twoform_inner_conjOperator (T : Cc →L[ℂ] Cc) (z w : Cc) :
    inner ℂ (twoform_conjOperator T z) w =
      conj (inner ℂ (T (twoform_lpConj z)) (twoform_lpConj w)) := by
  change inner ℂ (twoform_lpConj (T (twoform_lpConj z))) w = _
  rw [← twoform_inner_lpConj, twoform_lpConj_invol]

private theorem twoform_conjOperator_positive (T : Cc →L[ℂ] Cc) (hT : T.IsPositive) :
    (twoform_conjOperator T).IsPositive := by
  apply ContinuousLinearMap.isPositive_def.2
  constructor
  · intro z w
    change inner ℂ (twoform_conjOperator T z) w = inner ℂ z (twoform_conjOperator T w)
    rw [← inner_conj_symm z (twoform_conjOperator T w), twoform_inner_conjOperator,
      twoform_inner_conjOperator, starRingEnd_self_apply, hT.inner_left_eq_inner_right,
      inner_conj_symm]
  · intro z
    change 0 ≤ (inner ℂ (twoform_conjOperator T z) z).re
    rw [twoform_inner_conjOperator, Complex.conj_re]
    exact hT.re_inner_nonneg_left _

private theorem twoform_conjOperator_comp (T U : Cc →L[ℂ] Cc) :
    twoform_conjOperator (T.comp U) = (twoform_conjOperator T).comp (twoform_conjOperator U) := by
  ext z : 1
  change twoform_lpConj (T (U (twoform_lpConj z))) =
    twoform_lpConj (T (twoform_lpConj (twoform_lpConj (U (twoform_lpConj z)))))
  rw [twoform_lpConj_invol]

private theorem twoform_conjOperator_complexify (B : Cr →L[ℝ] Cr) :
    twoform_conjOperator (twoform_complexify B) = twoform_complexify B := by
  ext z : 1
  change twoform_lpConj (twoform_complexify B (twoform_lpConj z)) = twoform_complexify B z
  have hr : twoform_lpRe (twoform_lpConj z) = twoform_lpRe z :=
    lp.ext (funext fun i => by simp only [twoform_lpRe_apply, twoform_lpConj_apply, Complex.conj_re])
  have hi : twoform_lpIm (twoform_lpConj z) = -twoform_lpIm z :=
    lp.ext (funext fun i => by
      simp only [twoform_lpIm_apply, twoform_lpConj_apply, Complex.conj_im, lp.coeFn_neg, Pi.neg_apply])
  rw [twoform_complexify_apply, hr, hi, B.map_neg, (twoform_lpOfReal (ι := ι)).map_neg,
    (twoform_lpConj (ι := ι)).map_add, (twoform_lpConj (ι := ι)).map_smulₛₗ,
    (twoform_lpConj (ι := ι)).map_neg,
    twoform_lpConj_ofReal, twoform_lpConj_ofReal, Complex.conj_I, neg_smul, smul_neg,
    neg_neg, twoform_complexify_apply]

private noncomputable def twoform_realRestriction (S : Cc →L[ℂ] Cc) : Cr →L[ℝ] Cr :=
  twoform_lpRe.comp ((S.restrictScalars ℝ).comp twoform_lpOfReal)

private theorem twoform_ofReal_restriction (S : Cc →L[ℂ] Cc)
    (hS : twoform_conjOperator S = S) (x : Cr) :
    twoform_lpOfReal (twoform_realRestriction S x) = S (twoform_lpOfReal x) := by
  let z := S (twoform_lpOfReal x)
  have he := congrArg (fun T : Cc →L[ℂ] Cc => T (twoform_lpOfReal x)) hS
  change twoform_lpConj (S (twoform_lpConj (twoform_lpOfReal x))) = z at he
  rw [twoform_lpConj_ofReal] at he
  have hz : twoform_lpIm z = 0 := by
    apply lp.ext
    funext i
    have hc := congrArg (fun w : Cc => (w i).im) he
    rw [twoform_lpConj_apply, Complex.conj_im] at hc
    simp only [twoform_lpIm_apply, lp.coeFn_zero, Pi.zero_apply]
    linarith only [hc]
  change twoform_lpOfReal (twoform_lpRe z) = z
  simpa only [hz, (twoform_lpOfReal (ι := ι)).map_zero, smul_zero, add_zero]
    using twoform_lpOfReal_add_mul_I z

private theorem twoform_realRestriction_positive (S : Cc →L[ℂ] Cc)
    (hC : twoform_conjOperator S = S) (hS : S.IsPositive) :
    (twoform_realRestriction S).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).2
  constructor
  · intro x y
    have he := hS.inner_left_eq_inner_right (twoform_lpOfReal x) (twoform_lpOfReal y)
    rw [← twoform_ofReal_restriction S hC, ← twoform_ofReal_restriction S hC,
      twoform_inner_ofReal, twoform_inner_ofReal] at he
    exact Complex.ofReal_injective he
  · intro x
    have he := hS.re_inner_nonneg_left (twoform_lpOfReal x)
    rw [← twoform_ofReal_restriction S hC, twoform_inner_ofReal] at he
    exact he

/-- Existence and uniqueness of the positive root on the real coordinate Hilbert space. -/
theorem twoform_positiveSquareRoot_lp (B : Cr →L[ℝ] Cr) (hB : B.IsPositive) :
    ∃! S, isPositiveSquareRoot B S := by
  let : SMulCommClass ℝ (Cc →L[ℂ] Cc) (Cc →L[ℂ] Cc) := ⟨fun r T U => by
    ext x : 1
    change r • T (U x) = T (r • U x)
    exact ((T.restrictScalars ℝ).map_smul r (U x)).symm⟩
  let : IsScalarTower ℝ (Cc →L[ℂ] Cc) (Cc →L[ℂ] Cc) := ⟨fun _ _ _ => rfl⟩
  let : NonUnitalContinuousFunctionalCalculus ℝ (Cc →L[ℂ] Cc) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus (A := Cc →L[ℂ] Cc)
  let U := twoform_complexify B
  have hU : 0 ≤ U := ContinuousLinearMap.nonneg_iff_isPositive.mpr (twoform_complexify_positive B hB)
  let S := CFC.sqrt U
  have hS : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg U)
  have hSq : S.comp S = U := CFC.sqrt_mul_sqrt_self U hU
  have hconj : twoform_conjOperator S = S := by
    have hh : (twoform_conjOperator S).comp (twoform_conjOperator S) = U := by
      rw [← twoform_conjOperator_comp, hSq]
      exact twoform_conjOperator_complexify B
    exact (CFC.sqrt_unique hh (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (twoform_conjOperator_positive S hS))).symm
  let V := twoform_realRestriction S
  refine ⟨V, ⟨twoform_realRestriction_positive S hconj hS, ?_⟩, ?_⟩
  · ext x : 1
    apply Function.LeftInverse.injective twoform_lpRe_ofReal
    change twoform_lpOfReal (V (V x)) = _
    rw [twoform_ofReal_restriction S hconj, twoform_ofReal_restriction S hconj]
    rw [← ContinuousLinearMap.comp_apply, hSq]
    exact twoform_complexify_ofReal B x
  · intro W hW
    have hCW : twoform_complexify W = S := by
      have hh : (twoform_complexify W).comp (twoform_complexify W) = U := by
        rw [← twoform_complexify_comp, hW.2]
      exact (CFC.sqrt_unique hh (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (twoform_complexify_positive W hW.1))).symm
    ext x : 1
    apply Function.LeftInverse.injective twoform_lpRe_ofReal
    rw [twoform_ofReal_restriction S hconj]
    rw [← twoform_complexify_ofReal W, hCW]

end SpontaneousStochasticity.Twoform
