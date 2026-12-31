module

public import Algsuperdiff.Section4.Provider.Annular.AssemblyFeed
public import Homogenization.Ambient.ScalarMatrix
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdas
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Assembly.SplitIdentity
import Homogenization.Probability.LocalEllipticitySlices

/-!
# The scalar atom and its flux variational formula

Adapted from `AnomalousScaling/Prelim/Defs/Error.lean` and
`AnomalousScaling/Prelim/Compare/Flux.lean`.
-/

public section

open MeasureTheory hiding average
open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Observable Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section3.Provider.ErrorComparison
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Assembly
open scoped ENNReal

namespace AZCondensed.Prelim

noncomputable section

variable {d : ℕ}

private theorem scalarMatrix_eq_comparator (σ : PositiveScalar) :
    scalarMatrix (d := d) σ.1 = isotropicComparatorMatrix σ := by
  ext i j
  simp [scalarMatrix, isotropicComparatorMatrix, Matrix.one_apply]

private theorem scalarResponseSet_bddAbove_domain {U : Domain d}
    (a : CoeffOn U) (σ : PositiveScalar) : BddAbove (scalarResponseSet a σ) := by
  have hcont : Continuous fun e : Vec d ↦ responseJ U a (inverseSqrtLoad σ e) (sqrtLoad σ e) := by
    simp_rw [responseJ_eq_coarseMatrices_formula_canonical]
    unfold inverseSqrtLoad sqrtLoad vecDot matVecMul
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨C, ?_⟩
  rintro r ⟨e, he, rfl⟩
  have hem : e ∈ Metric.closedBall (0 : Vec d) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h := PiLp.norm_apply_le (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d)) i
    exact h.trans_eq he
  exact (le_abs_self _).trans (hC e hem)

private theorem atomBlock_eq_max_scalar [NeZero d]
    (U : Domain d) (a : CoeffOn U) (σ : PositiveScalar) :
    sSup {m : ℝ | ∃ e : FullBlockVec d, Book.Ch02.fullBlockVecNormSq e = 1 ∧
      m = doubledResponseJ U a
        (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixInvSqrt (isotropicComparatorMatrix σ)) e))
        (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixSqrt (isotropicComparatorMatrix σ)) e))} =
      max (scalarResponseMax a σ) (scalarResponseMax a.transpose σ) := by
  let M := max (scalarResponseMax a σ) (scalarResponseMax a.transpose σ)
  let K (b : CoeffOn U) (x : Vec d) := responseJ U b (inverseSqrtLoad σ x) (sqrtLoad σ x)
  let L (e : FullBlockVec d) := doubledResponseJ U a
    (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixInvSqrt (isotropicComparatorMatrix σ)) e))
    (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixSqrt (isotropicComparatorMatrix σ)) e))
  let B : Set ℝ := {m | ∃ e : FullBlockVec d, Book.Ch02.fullBlockVecNormSq e = 1 ∧ m = L e}
  change sSup B = M
  have hunit (b : CoeffOn U) (hb : b = a ∨ b = a.transpose) (e : Vec d) (he : vecNormSq e = 1) :
      K b e ≤ M := by
    have hu : vecNorm e = 1 := by
      rw [← vecNorm_sq_eq_vecNormSq] at he
      exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 he
    have hle : K b e ≤ scalarResponseMax b σ :=
      le_csSup (scalarResponseSet_bddAbove_domain b σ) ⟨e, hu, rfl⟩
    rcases hb with rfl | rfl
    · exact hle.trans (le_max_left _ _)
    · exact hle.trans (le_max_right _ _)
  have hhom (b : CoeffOn U) (c : ℝ) (x : Vec d) : K b (c • x) = c ^ 2 * K b x := by
    simp only [K, inverseSqrtLoad, sqrtLoad, smul_comm _ c x]
    exact responseJ_smul c _ _
  have hzero (b : CoeffOn U) : K b 0 = 0 := by simpa using hhom b 0 0
  have hbound (b : CoeffOn U) (hb : b = a ∨ b = a.transpose) (x : Vec d) :
      K b x ≤ vecNormSq x * M := by
    by_cases hx : x = 0
    · simp [hx, hzero, vecNormSq, vecDot]
    let r := Real.sqrt (vecNormSq x)
    have hr : 0 < r := Real.sqrt_pos.2
      (lt_of_le_of_ne (vecNormSq_nonneg x) (fun h ↦ hx (vecNormSq_eq_zero h.symm)))
    have hr2 : r ^ 2 = vecNormSq x := Real.sq_sqrt (vecNormSq_nonneg x)
    let e := r⁻¹ • x
    have he : vecNormSq e = 1 := by
      change vecNormSq (r⁻¹ • x) = 1
      rw [vecNormSq_smul, ← hr2, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
    have hxe : r • e = x := smul_inv_smul₀ hr.ne' x
    rw [← hxe, hhom, hxe, ← hr2]
    exact mul_le_mul_of_nonneg_left (hunit b hb e he) (sq_nonneg _)
  have hM : 0 ≤ M := by
    apply le_max_of_le_left
    exact Real.sSup_nonneg (by rintro x ⟨e, _, rfl⟩; exact responseJ_nonneg U a _ _)
  have hsplit (e : FullBlockVec d) :
      L e = (1 / 2) * K a ((fun i ↦ e (Sum.inl i)) - (fun i ↦ e (Sum.inr i))) +
        (1 / 2) * K a.transpose ((fun i ↦ e (Sum.inl i)) + (fun i ↦ e (Sum.inr i))) := by
    unfold L
    rw [← scalarMatrix_eq_comparator,
      ofFullBlockVec_constantFullBlockMatrixInvSqrt_scalarMatrix σ.2,
      ofFullBlockVec_constantFullBlockMatrixSqrt_scalarMatrix σ.2,
      doubledResponseJ_eq_half_responseJ_adjoint_sum]
    simp only [← smul_sub, ← smul_add, add_comm ((Real.sqrt σ.1)⁻¹ • (fun i ↦ e (Sum.inr i)))]
    rfl
  have hB (z : ℝ) (hz : z ∈ B) : z ≤ M := by
    obtain ⟨e, he, rfl⟩ := hz
    let x : Vec d := fun i ↦ e (Sum.inl i)
    let y : Vec d := fun i ↦ e (Sum.inr i)
    have hxy : vecNormSq x + vecNormSq y = 1 := (fullBlockVecNormSq_eq_add e).symm.trans he
    rw [hsplit]
    change (1 / 2) * K a (x - y) + (1 / 2) * K a.transpose (x + y) ≤ M
    have hp : vecNormSq (x - y) + vecNormSq (x + y) = 2 := by
      calc
        _ = 2 * (vecNormSq x + vecNormSq y) := by
          simp only [vecNormSq, vecDot, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [hxy]; norm_num
    have h1 := hbound a (Or.inl rfl) (x - y)
    have h2 := hbound a.transpose (Or.inr rfl) (x + y)
    have h3 := congrArg (· * M) hp
    nlinarith only [h1, h2, h3]
  have hBbdd : BddAbove B := ⟨_, hB⟩
  have hmem (e : Vec d) (he : vecNorm e = 1) : K a e ∈ B ∧ K a.transpose e ∈ B := by
    have he2 : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
    let t := Real.sqrt 2 / 2
    have ht : t ^ 2 = 1 / 2 := by
      rw [show t = _ from rfl, div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have ht2 : (2 * t) ^ 2 = 2 := by rw [mul_pow, ht]; norm_num
    have hnorm (c : ℝ) (hc : c ^ 2 = 1 / 2) : vecNormSq (c • e) = 1 / 2 := by
      rw [vecNormSq_smul, hc, he2, mul_one]
    constructor
    · refine ⟨Sum.elim (t • e) ((-t) • e), ?_, ?_⟩
      · rw [fullBlockVecNormSq_eq_add]
        change vecNormSq (t • e) + vecNormSq ((-t) • e) = 1
        rw [hnorm t ht, hnorm (-t) (by rwa [neg_sq])]
        norm_num
      · rw [hsplit]
        change K a e = (1 / 2) * K a (t • e - (-t) • e) +
          (1 / 2) * K a.transpose (t • e + (-t) • e)
        rw [show t • e - (-t) • e = (2 * t) • e by module,
          show t • e + (-t) • e = 0 by module, hhom, ht2, hzero]
        ring
    · refine ⟨Sum.elim (t • e) (t • e), ?_, ?_⟩
      · rw [fullBlockVecNormSq_eq_add]
        change vecNormSq (t • e) + vecNormSq (t • e) = 1
        rw [hnorm t ht]
        norm_num
      · rw [hsplit]
        change K a.transpose e = (1 / 2) * K a (t • e - t • e) +
          (1 / 2) * K a.transpose (t • e + t • e)
        rw [sub_self, show t • e + t • e = (2 * t) • e by module, hhom, ht2, hzero]
        ring
  have hB0 : 0 ≤ sSup B := by
    obtain ⟨e, he⟩ : ∃ e : Vec d, vecNorm e = 1 := by
      let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      refine ⟨basisVec i, ?_⟩
      have hh := vecNorm_sq_eq_vecNormSq (basisVec i)
      rw [vecNormSq_basisVec] at hh
      exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 hh
    exact (responseJ_nonneg U a _ _).trans (le_csSup hBbdd (hmem e he).1)
  refine le_antisymm (Real.sSup_le hB hM) (max_le (Real.sSup_le ?_ hB0) (Real.sSup_le ?_ hB0))
  · rintro r ⟨e, he, rfl⟩
    exact le_csSup hBbdd (hmem e he).1
  · rintro r ⟨e, he, rfl⟩
    exact le_csSup hBbdd (hmem e he).2

private theorem atom_energy_nonneg {U : Domain d} {b : CoeffOn U} (v : Solution U b) :
    0 ≤ average U (fun x ↦ vecNormSq (v.toH1.grad x)) := by
  unfold average
  exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _)

private theorem atom_responseValue_smul {U : Domain d} (b : CoeffOn U)
    (ν : ℝ) (σ : PositiveScalar)
    (hb : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)),
      symmPart (b x) = scalarMatrix ν)
    (v : Solution U b) (e : Vec d) (t : ℝ) :
    responseValue U b (inverseSqrtLoad σ e) (sqrtLoad σ e) (t • v) =
      -(ν / 2 * t ^ 2) * average U (fun x ↦ vecNormSq (v.toH1.grad x)) -
      (t * (Real.sqrt σ.1)⁻¹) * vecDot e
        (averageVec U (fun x ↦ matVecMul (b x - isotropicComparatorMatrix σ) (v.toH1.grad x))) := by
  let f := fun x ↦ matVecMul (b x - isotropicComparatorMatrix σ) (v.toH1.grad x)
  have hEll : IsAEEllipticFieldOn b.lam b.Lam (U : Set (Vec d)) b.toCoeffField :=
    ⟨U.measurableSet, b.aeStronglyMeasurable, b.aeElliptic⟩
  have hgrad := v.toH1.grad_memVectorL2
  have hF : MemVectorL2 (U : Set (Vec d)) f := by
    have h := (hEll.memVectorL2_matVecMul hgrad).sub (hgrad.const_smul σ.1)
    change MemVectorL2 (U : Set (Vec d)) (fun x ↦ matVecMul (b x) (v.toH1.grad x) -
      σ.1 • v.toH1.grad x) at h
    convert h using 1
    funext x
    change matVecMul (b x - isotropicComparatorMatrix σ) (v.toH1.grad x) = _
    rw [sub_matVecMul, ← scalarMatrix_eq_comparator, matVecMul_scalarMatrix]
  have hE : Integrable (fun x ↦ vecNormSq (v.toH1.grad x)) (volumeMeasureOn (U : Set (Vec d))) :=
    integrableOn_vecDot_of_memVectorL2 hgrad hgrad
  have hdot : Integrable (fun x ↦ vecDot e (f x)) (volumeMeasureOn (U : Set (Vec d))) :=
    integrableOn_vecDot_of_memVectorL2 (memLp_const e) hF
  have hs : Real.sqrt σ.1 = (Real.sqrt σ.1)⁻¹ * σ.1 := by
    rw [inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.2 σ.2).ne', Real.mul_self_sqrt σ.2.le]
  have hpt : responseIntegrand U b (inverseSqrtLoad σ e) (sqrtLoad σ e) (t • v)
      =ᵐ[volumeMeasureOn (U : Set (Vec d))]
      fun x ↦ -(ν / 2 * t ^ 2) * vecNormSq (v.toH1.grad x) -
        (t * (Real.sqrt σ.1)⁻¹) * vecDot e (f x) := by
    filter_upwards [hb] with x hx
    have hgv : (t • v).toH1.grad x = t • v.toH1.grad x := rfl
    unfold responseIntegrand
    rw [hx, hgv, matVecMul_scalarMatrix, matVecMul_smul, vecDot_smul_left,
      vecDot_smul_right]
    simp only [inverseSqrtLoad, sqrtLoad, vecDot_smul_left, vecDot_smul_right]
    have hf : f x = matVecMul (b x) (v.toH1.grad x) - σ.1 • v.toH1.grad x := by
      change matVecMul (b x - isotropicComparatorMatrix σ) (v.toH1.grad x) = _
      rw [sub_matVecMul, ← scalarMatrix_eq_comparator, matVecMul_scalarMatrix]
    rw [hf]
    simp only [sub_eq_add_neg, vecDot_add_right, vecDot_neg_right, vecDot_smul_right]
    change _ = -(ν / 2 * t ^ 2) * vecDot (v.toH1.grad x) (v.toH1.grad x) - _
    linear_combination t * vecDot e (v.toH1.grad x) * hs
  unfold responseValue average
  rw [integral_congr_ae hpt, integral_sub (hE.const_mul (-(ν / 2 * t ^ 2))) (hdot.const_mul (t * (Real.sqrt σ.1)⁻¹)),
    integral_const_mul, integral_const_mul]
  have havg := average_vecDot_const_eq_vecDot_averageVec (U := U) (G := f)
    (fun i ↦ (hF.eval i).integrable one_le_two) e
  unfold average at havg
  change _ = _ - t * (Real.sqrt σ.1)⁻¹ * vecDot e (averageVec U f)
  rw [← havg]
  ring

/-- Equation (3.2). The normalized doubled response is the larger of the two scalar maxima. For a
coefficient with scalar symmetric part, this is the squared averaged flux discrepancy divided by the
normalized gradient energy, optimized over both harmonic classes with nonzero gradient. The argument
is valid on every Chapter 2 domain, and the block value set is the ABK normalized value set when the
domain is a triadic cube. -/
theorem atom_response_variational_identity [NeZero d] (U : Domain d)
    (a : CoeffOn U) (σ : PositiveScalar) {ν : ℝ} (hν : 0 < ν)
    (ha : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), symmPart (a x) = scalarMatrix ν) :
    let J := sSup {m : ℝ | ∃ e : FullBlockVec d, Book.Ch02.fullBlockVecNormSq e = 1 ∧
      m = doubledResponseJ U a
        (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixInvSqrt (isotropicComparatorMatrix σ)) e))
        (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixSqrt (isotropicComparatorMatrix σ)) e))}
    let V : Set ℝ :=
      {r : ℝ | ∃ b : CoeffOn U, (b = a ∨ b = a.transpose) ∧
        ∃ v : Solution U b, 0 < average U (fun x ↦ vecNormSq (v.toH1.grad x)) ∧
          r = vecNormSq (averageVec U (fun x ↦
            matVecMul (b x - isotropicComparatorMatrix σ) (v.toH1.grad x))) /
            average U (fun x ↦ vecNormSq (v.toH1.grad x))}
    J = max (scalarResponseMax a σ) (scalarResponseMax a.transpose σ) ∧
      BddAbove V ∧ J = (2 * σ.1 * ν)⁻¹ * sSup V := by
  let J := sSup {m : ℝ | ∃ e : FullBlockVec d, Book.Ch02.fullBlockVecNormSq e = 1 ∧
      m = doubledResponseJ U a
        (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixInvSqrt (isotropicComparatorMatrix σ)) e))
        (ofFullBlockVec (Matrix.mulVec (Book.Ch02.constantFullBlockMatrixSqrt (isotropicComparatorMatrix σ)) e))}
  let E (b : CoeffOn U) (v : Solution U b) := average U (fun x ↦ vecNormSq (v.toH1.grad x))
  let Y (b : CoeffOn U) (v : Solution U b) :=
    averageVec U (fun x ↦ matVecMul (b x - isotropicComparatorMatrix σ) (v.toH1.grad x))
  let V : Set ℝ := {r | ∃ b : CoeffOn U, (b = a ∨ b = a.transpose) ∧
    ∃ v : Solution U b, 0 < E b v ∧ r = vecNormSq (Y b v) / E b v}
  change J = max (scalarResponseMax a σ) (scalarResponseMax a.transpose σ) ∧
    BddAbove V ∧ J = (2 * σ.1 * ν)⁻¹ * sSup V
  have hblock := atomBlock_eq_max_scalar U a σ
  refine ⟨hblock, ?_⟩
  let s := Real.sqrt σ.1
  have hs : 0 < s := Real.sqrt_pos.2 σ.2
  have hs2 : s ^ 2 = σ.1 := Real.sq_sqrt σ.2.le
  have hc : 0 < 2 * σ.1 * ν := mul_pos (mul_pos (by norm_num) σ.2) hν
  have hJ0 : 0 ≤ J := by
    rw [show J = _ from hblock]
    apply le_max_of_le_left
    exact Real.sSup_nonneg (by rintro x ⟨e, _, rfl⟩; exact responseJ_nonneg U a _ _)
  have hV0 : 0 ≤ sSup V := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨b, _, v, hv, rfl⟩
    exact div_nonneg (vecNormSq_nonneg _) hv.le
  have hsym (b : CoeffOn U) (hb : b = a ∨ b = a.transpose) :
      ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), symmPart (b x) = scalarMatrix ν := by
    rcases hb with rfl | rfl
    · exact ha
    · filter_upwards [ha] with x hx
      rw [show symmPart (a.transpose x) = symmPart (a x) by
        ext i j
        simp [symmPart, matTranspose, add_comm]]
      exact hx
  have hscalar (b : CoeffOn U) (hb : b = a ∨ b = a.transpose) (e : Vec d) (he : vecNormSq e = 1) :
      responseJ U b (inverseSqrtLoad σ e) (sqrtLoad σ e) ≤ J := by
    have hu : vecNorm e = 1 := by
      rw [← vecNorm_sq_eq_vecNormSq] at he
      exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 he
    rw [show J = _ from hblock]
    have hle : responseJ U b (inverseSqrtLoad σ e) (sqrtLoad σ e) ≤ scalarResponseMax b σ :=
      le_csSup (scalarResponseSet_bddAbove_domain b σ) ⟨e, hu, rfl⟩
    rcases hb with rfl | rfl
    · exact hle.trans (le_max_left _ _)
    · exact hle.trans (le_max_right _ _)
  have hvalue (b : CoeffOn U) (hb : b = a ∨ b = a.transpose) (v : Solution U b)
      (e : Vec d) (t : ℝ) :
      responseValue U b (inverseSqrtLoad σ e) (sqrtLoad σ e) (t • v) =
        -(ν / 2 * t ^ 2) * E b v - t * s⁻¹ * vecDot e (Y b v) :=
    atom_responseValue_smul b ν σ (hsym b hb) v e t
  have hVbound : ∀ r ∈ V, r ≤ (2 * σ.1 * ν) * J := by
    rintro r ⟨b, hb, v, hv, rfl⟩
    by_cases hz : vecNormSq (Y b v) = 0
    · rw [hz, zero_div]
      exact mul_nonneg hc.le hJ0
    let c := Real.sqrt (vecNormSq (Y b v))
    have hc0 : 0 < c := Real.sqrt_pos.2
      (lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hz))
    have hc2 : c ^ 2 = vecNormSq (Y b v) := Real.sq_sqrt (vecNormSq_nonneg _)
    let e := c⁻¹ • Y b v
    have he : vecNormSq e = 1 := by
      change vecNormSq (c⁻¹ • Y b v) = 1
      rw [vecNormSq_smul, ← hc2, ← mul_pow, inv_mul_cancel₀ hc0.ne', one_pow]
    have heY : vecDot e (Y b v) = c := by
      change vecDot (c⁻¹ • Y b v) (Y b v) = c
      rw [vecDot_smul_left, ← show vecNormSq (Y b v) = vecDot (Y b v) (Y b v) from rfl,
        ← hc2, pow_two, inv_mul_cancel_left₀ hc0.ne']
    let t := -(c / (s * ν * E b v))
    obtain ⟨w, _, hw⟩ := (responseExistenceTheory U b).exists_maximizer
      (inverseSqrtLoad σ e) (sqrtLoad σ e)
    have htest := ((hw (t • v)).trans_eq (responseJ_eq_responseValue_of_isResponseMaximizer hw).symm).trans
      (hscalar b hb e he)
    rw [hvalue b hb v e t, heY] at htest
    have hopt : -(ν / 2 * t ^ 2) * E b v - t * s⁻¹ * c =
        (vecNormSq (Y b v) / E b v) / (2 * σ.1 * ν) := by
      rw [← hc2, ← hs2]
      dsimp only [t]
      field_simp [hs.ne', hν.ne', hv.ne']
      ring
    rw [hopt, div_le_iff₀ hc] at htest
    simpa only [mul_comm J] using htest
  have hVbdd : BddAbove V := ⟨_, hVbound⟩
  refine ⟨hVbdd, ?_⟩
  have hupper (b : CoeffOn U) (hb : b = a ∨ b = a.transpose) (e : Vec d) (he : vecNorm e = 1) :
      responseJ U b (inverseSqrtLoad σ e) (sqrtLoad σ e) ≤
        (2 * σ.1 * ν)⁻¹ * sSup V := by
    obtain ⟨v, _, hv⟩ := (responseExistenceTheory U b).exists_maximizer
      (inverseSqrtLoad σ e) (sqrtLoad σ e)
    have henergy : variationEnergyValue U b v = ν * E b v := by
      have hpt : variationEnergyIntegrand U b v =ᵐ[volumeMeasureOn (U : Set (Vec d))]
          fun x ↦ ν * vecNormSq (v.toH1.grad x) := by
        filter_upwards [hsym b hb] with x hx
        simp only [variationEnergyIntegrand, hx, matVecMul_scalarMatrix, vecDot_smul_right, vecNormSq]
      dsimp only [variationEnergyValue, E, average]
      rw [integral_congr_ae hpt, integral_const_mul]
      ring
    have hJ := responseJ_eq_energy_of_isResponseMaximizer hv
    rw [henergy] at hJ
    have hE0 : 0 ≤ E b v := atom_energy_nonneg v
    rcases hE0.eq_or_lt with h0 | hpos
    · rw [hJ, ← h0, mul_zero, mul_zero]
      exact mul_nonneg (inv_nonneg.2 hc.le) hV0
    have hE : 0 < E b v := hpos
    have ht := hvalue b hb v e 1
    have hone : responseValue U b (inverseSqrtLoad σ e) (sqrtLoad σ e) ((1 : ℝ) • v) =
        responseValue U b (inverseSqrtLoad σ e) (sqrtLoad σ e) v := by
      unfold responseValue
      congr 1
      funext x
      simp [responseIntegrand]
    rw [hone, one_pow, mul_one, one_mul, ← responseJ_eq_responseValue_of_isResponseMaximizer hv,
      hJ] at ht
    have hrel : vecDot e (Y b v) = -(s * (ν * E b v)) := by
      have hh : s⁻¹ * vecDot e (Y b v) = -(ν * E b v) := by linarith only [ht]
      rw [inv_mul_eq_div, div_eq_iff hs.ne'] at hh
      rw [hh]
      ring
    have hCS := sq_vecDot_le_vecNormSq_mul_vecNormSq e (Y b v)
    rw [← vecNorm_sq_eq_vecNormSq e, he, one_pow, one_mul,
      hrel, neg_sq, mul_pow, mul_pow, hs2] at hCS
    have hratio : (2 * σ.1 * ν) * responseJ U b (inverseSqrtLoad σ e) (sqrtLoad σ e) ≤
        vecNormSq (Y b v) / E b v := by
      rw [hJ, le_div_iff₀ hE]
      nlinarith only [hCS]
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm _ (2 * σ.1 * ν)]
    exact hratio.trans (le_csSup hVbdd ⟨b, hb, v, hE, rfl⟩)
  apply le_antisymm
  · rw [show J = _ from hblock]
    refine max_le (Real.sSup_le ?_ (mul_nonneg (inv_nonneg.2 hc.le) hV0))
      (Real.sSup_le ?_ (mul_nonneg (inv_nonneg.2 hc.le) hV0))
    · rintro r ⟨e, he, rfl⟩
      exact hupper a (Or.inl rfl) e he
    · rintro r ⟨e, he, rfl⟩
      exact hupper a.transpose (Or.inr rfl) e he
  · rw [inv_mul_le_iff₀ hc]
    exact Real.sSup_le hVbound (mul_nonneg hc.le hJ0)

end

end AZCondensed.Prelim
