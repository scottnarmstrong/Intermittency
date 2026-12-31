module

public import MatrixChaos.Frozen.Defs.euclidNorm
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.SigmaOne.Law.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import MatrixChaos.Spectra.Moments.Mass
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.QR.Law.Norms
import ScalarMultifractal.QR.Pointwise.Algebra
import ScalarMultifractal.SigmaOne.Law.Moments
import ScalarMultifractal.SigmaOne.Law.Tilting
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # The one-vector law and the upper bounds (Lemma 9.4)

Source: `sections/09-thin.tex:49, 55-56`. Clause (b): `log(e · Y_t e)` is Gaussian. The half line
`{Z_t ≥ x₂}`, `x₂ ≥ x_*`, is bounded by the union over the coordinate vectors, and `{Z_t ≤ x₁}`,
`x₁ ≤ x_*`, by the half space that separates `{z : 2 max_i z_i - 1 ≤ x₁}` from `ℓ` at the nearest
point. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos Homogenization
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

theorem euclidNorm_sq_eq_dotProduct (v : Fin d → ℝ) : euclidNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

/-- `e · (e^{-t} AᵗA) e = e^{-t} |A e|²`. -/
theorem vecDot_gram_eq (t : ℝ) (A : Mat d) (e : Vec d) :
    vecDot e (matVecMul (Real.exp (-t) • (A.transpose * A)) e) =
      Real.exp (-t) * euclidNorm (A *ᵥ e) ^ 2 := by
  change e ⬝ᵥ ((Real.exp (-t) • (Aᵀ * A)) *ᵥ e) = _
  rw [euclidNorm_sq_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

private theorem dotProduct_self_of_vecNorm {e : Vec d} (he : Book.Ch02.vecNorm e = 1) :
    e ⬝ᵥ e = 1 := by
  have h : euclidNorm e = 1 := by
    rw [← he]
    simp only [euclidNorm, dotProduct, Book.Ch02.vecNorm, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, sq_abs, ← sq]
  rwa [euclidNorm, Real.sqrt_eq_one] at h

/-- `e · (e^{-t} AᵗA) e > 0` for `A` invertible and `e` a unit vector. -/
theorem vecDot_gram_pos {t : ℝ} {A : Mat d} (hA : A.det ≠ 0) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) :
    0 < vecDot e (matVecMul (Real.exp (-t) • (A.transpose * A)) e) := by
  rw [vecDot_gram_eq, euclidNorm_sq_eq_dotProduct]
  refine mul_pos (Real.exp_pos _) ((Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne' ?_)
  intro h
  have he0 : e = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA (dotProduct_self_eq_zero.1 h)
  have he' := dotProduct_self_of_vecNorm he
  rw [he0, zero_dotProduct] at he'
  exact zero_ne_one he'

/-- Lemma 9.4 (b): for a unit vector `e` and `t > 0`, `log(e · Y_t e)` is Gaussian with mean `x_* t`
and variance `4t/(d + 2)`. -/
theorem hasLaw_log_vecDot_gram (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (vecDot e (matVecMul
        (Real.exp (-(t : ℝ)) • ((brownianSL hG t ω).transpose * brownianSL hG t ω)) e)))
      (gaussianReal (-(2 / ((d : ℝ) + 2)) * t) (4 * (t : ℝ) / ((d : ℝ) + 2)).toNNReal) P := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) + 2 ≠ 0 := by linarith
  have he' := dotProduct_self_of_vecNorm he
  obtain ⟨V, -, -, hdet, hFV⟩ := exists_transpose_version hd hG
  have h := gaussianReal_const_mul (hasLaw_log_norm_brownianSL hd hG he' t).1 2
  have h' := gaussianReal_const_add h (-(t : ℝ))
  have hm : 2 * (aHat d * t) + -(t : ℝ) = -(2 / ((d : ℝ) + 2)) * t := by
    simp only [aHat, tensorA, tensorB, tensorC]
    field_simp
    ring
  have hv : NNReal.mk (2 ^ 2) (sq_nonneg 2) * Real.toNNReal (bHat d * t) =
      (4 * (t : ℝ) / ((d : ℝ) + 2)).toNNReal := by
    have hb : bHat d = 1 / ((d : ℝ) + 2) := by
      simp only [bHat, tensorB]
      field_simp
    rw [← NNReal.coe_inj, NNReal.coe_mul, hb, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), NNReal.coe_mk]
    ring
  rw [hm, hv] at h'
  refine h'.congr ?_
  filter_upwards [hFV t] with ω hω
  have hF : (brownianSL hG t ω).det ≠ 0 := by
    rw [hω, det_transpose, hdet]
    exact one_ne_zero
  have hne : euclidNorm (brownianSL hG t ω *ᵥ e) ≠ 0 := by
    intro h0
    have h := vecDot_gram_pos (t := t) hF he
    rw [vecDot_gram_eq, h0, zero_pow two_ne_zero, mul_zero] at h
    exact h.false
  rw [vecDot_gram_eq, Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hne), Real.log_exp,
    Real.log_pow]
  push_cast
  ring

/-- `P[Z_t ≥ x] ≤ C e^{-J_e(x) t}` for `x ≥ x_*`, `J_e(x) = (d + 2)(x - x_*)²/8`. -/
theorem exists_measure_le_normRate_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {x : ℝ}
    (hx : -(2 / ((d : ℝ) + 2)) ≤ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, 0 < t → P {ω | x ≤ normRate t (brownianSL hG t ω)} ≤
      ENNReal.ofReal (C *
        Real.exp (-(((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2) * t)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  set xs := -(2 / ((d : ℝ) + 2)) with hxs
  set s := ((d : ℝ) + 2) / 4 * (x - xs) with hs
  have hs0 : 0 ≤ s := mul_nonneg (by positivity) (sub_nonneg.2 hx)
  refine ⟨d * Real.exp (s * Real.log d), by positivity, fun t ht => ?_⟩
  have ht' : (0 : ℝ) < t := ht
  let X (a : Fin d) (ω : Ω) : ℝ := Real.log (vecDot (Pi.single a 1) (matVecMul
    (Real.exp (-(t : ℝ)) • ((brownianSL hG t ω).transpose * brownianSL hG t ω)) (Pi.single a 1)))
  have hlaw (a : Fin d) : HasLaw (X a) (gaussianReal (xs * t)
      (4 * (t : ℝ) / ((d : ℝ) + 2)).toNNReal) P := by
    refine hasLaw_log_vecDot_gram hd hG ?_ t
    exact (PiLp.norm_single 2 (fun _ : Fin d => ℝ) a (1 : ℝ)).trans (by simp)
  obtain ⟨V, -, -, hdet, hFV⟩ := exists_transpose_version hd hG
  have : NeZero d := ⟨by omega⟩
  have hsub : ∀ᵐ ω ∂P, x ≤ normRate t (brownianSL hG t ω) →
      ω ∈ ⋃ a, {ω | x * t - Real.log d ≤ X a ω} := by
    filter_upwards [hFV t] with ω hω hZ
    have hdet0 : (V t ω).det ≠ 0 := by rw [hdet]; exact one_ne_zero
    have h0 := (sup_qrLog_le_log_matrixOpNorm hdet0).1
    set F := brownianSL hG t ω with hF
    have hop : matrixOpNorm (V t ω) = matrixOpNorm F := by
      rw [hω, Spectra.matrixOpNorm_transpose]
    rw [hω, normRate_transpose_eq ht h0, hop] at hZ
    have hcol (a : Fin d) : euclidNorm (F *ᵥ Pi.single a 1) ^ 2 = ∑ i, F i a ^ 2 := by
      rw [euclidNorm_sq_eq_dotProduct, mulVec_single_one]
      simp only [dotProduct, col_apply, sq]
    have hsum : matrixOpNorm F ^ 2 ≤ ∑ a, euclidNorm (F *ᵥ Pi.single a 1) ^ 2 := by
      refine (pow_le_pow_left₀ (hop ▸ h0.le)
        (QR.Pointwise.matrixOpNorm_le_frobNorm F) 2).trans_eq ?_
      rw [frobNorm_sq_eq_sum_entries, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (hcol a).symm
    obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, matrixOpNorm F ^ 2 / d ≤
        euclidNorm (F *ᵥ Pi.single a 1) ^ 2 := by
      refine Finset.exists_le_of_sum_le Finset.univ_nonempty (le_trans (le_of_eq ?_) hsum)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    rw [hop] at h0
    have h3 : 0 < matrixOpNorm F ^ 2 / d := by positivity
    have h4 := Real.log_le_log h3 ha
    rw [Real.log_div (by positivity) hd0.ne', Real.log_pow] at h4
    have h5 : (x + 1) * t ≤ 2 * Real.log (matrixOpNorm F) := (le_div_iff₀ ht').1 (by linarith)
    change x * t - Real.log d ≤ Real.log _
    rw [vecDot_gram_eq, Real.log_mul (Real.exp_ne_zero _) (h3.trans_le ha).ne', Real.log_exp]
    push_cast at h4
    linarith
  have hone (a : Fin d) : P {ω | x * t - Real.log d ≤ X a ω} ≤
      ENNReal.ofReal (Real.exp (s * Real.log d) *
        Real.exp (-(((d : ℝ) + 2) / 8 * (x - xs) ^ 2) * t)) := by
    have hle := measure_le_exp_mul_lintegral ((hlaw a).aemeasurable.const_mul s)
      (S := {ω | x * t - Real.log d ≤ X a ω}) (b := s * (x * t - Real.log d))
      fun ω hω => mul_le_mul_of_nonneg_left hω hs0
    refine hle.trans ?_
    rw [lintegral_exp_mul_of_hasLaw_gaussianReal (hlaw a) s,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
      Real.coe_toNNReal _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_))
    simp only [hs]
    field_simp
    ring
  calc P {ω | x ≤ normRate t (brownianSL hG t ω)}
      ≤ P (⋃ a, {ω | x * t - Real.log d ≤ X a ω}) := measure_mono_ae hsub
    _ ≤ ∑ a : Fin d, P {ω | x * t - Real.log d ≤ X a ω} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin d, _ := Finset.sum_le_sum fun a _ => hone a
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), ← mul_assoc]

/-- The half space at the minimizer `z₁` of `J` on `{2 max_i z_i - 1 ≤ x₁}`, `x₁ ≤ x_*`:
`(z₁ - ℓ) · (y - z₁) ≥ 0` for every `y` of that set. -/
private theorem dotProduct_sub_nonneg_of_min [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x)
    (hxs : x ≤ -(2 / ((d : ℝ) + 2))) {z y : Fin d → ℝ} (hz : ∑ i, z i = 0) (hy : ∑ i, y i = 0)
    (hzx : 2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x)
    (hyx : 2 * Finset.univ.sup' Finset.univ_nonempty y - 1 ≤ x)
    (hJ : sigmaOneRate hd x hx = (∑ i, (z i - ScalarMultifractal.qrDrift d hd i) ^ 2) /
      (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))))) :
    0 ≤ ∑ i, (z i - ScalarMultifractal.qrDrift d hd i) * (y i - z i) := by
  have hk := Rate.rateVar_pos hd
  set A := ∑ i, (z i - ScalarMultifractal.qrDrift d hd i) * (y i - z i) with hA
  set B := ∑ i, (y i - z i) ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : 0 ≤ 2 * A + s * B := by
    let p : Fin d → ℝ := fun i => z i + s * (y i - z i)
    have hp0 : ∑ i, p i = 0 := by
      simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz, hy]
      ring
    have hp1 : 2 * Finset.univ.sup' Finset.univ_nonempty p - 1 ≤ x := by
      have h : Finset.univ.sup' Finset.univ_nonempty p ≤ (x + 1) / 2 := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        have h1 : z i ≤ (x + 1) / 2 :=
          (Finset.le_sup' z (Finset.mem_univ i)).trans (by linarith)
        have h2 : y i ≤ (x + 1) / 2 :=
          (Finset.le_sup' y (Finset.mem_univ i)).trans (by linarith)
        have h3 := mul_le_mul_of_nonneg_left h2 hs0.le
        have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs1)
        simp only [p]
        linarith
      linarith
    have hp2 : -1 ≤ 2 * Finset.univ.sup' Finset.univ_nonempty p - 1 := by
      linarith [Rate.sup_nonneg_of_sum_eq_zero hp0]
    have h1 := (Rate.sigmaOneRate_le_of_mem_uIcc hd hp2 hx (Set.mem_uIcc_of_le hp1 hxs)).trans
      (Rate.sigmaOneRate_le hd hp2 hp0 rfl)
    rw [hJ, div_le_div_iff_of_pos_right (by positivity)] at h1
    have h2 : ∑ i, (p i - ScalarMultifractal.qrDrift d hd i) ^ 2 =
        ∑ i, (z i - ScalarMultifractal.qrDrift d hd i) ^ 2 + s * (2 * A + s * B) := by
      simp only [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib, p]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    exact nonneg_of_mul_nonneg_right (by linarith) hs0
  by_contra hneg
  have hneg' : 0 < -A := by linarith
  have h := key (min 1 (-A / (B + 1))) (lt_min one_pos (by positivity)) (min_le_left _ _)
  have h1 : min 1 (-A / (B + 1)) * B ≤ -A := by
    have h2 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (-A / (B + 1)))
    have h3 : 0 ≤ min 1 (-A / (B + 1)) := le_min zero_le_one (by positivity)
    linarith
  linarith

/-- `P[Z_t ≤ x] ≤ e^{-J(x) t}` for `-1 ≤ x ≤ x_*`. -/
theorem measure_normRate_le_le [NeZero d] (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {x : ℝ} (hx : -1 ≤ x) (hxs : x ≤ -(2 / ((d : ℝ) + 2))) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | normRate t (brownianSL hG t ω) ≤ x} ≤
      ENNReal.ofReal (Real.exp (-sigmaOneRate hd x hx * t)) := by
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨V, hVm, hV, hdet, hFV⟩ := exists_transpose_version hd hG
  have hdet0 (t : ℝ≥0) (ω : Ω) : (V t ω).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hk := Rate.rateVar_pos hd
  obtain ⟨z, hz, hzx, hJ⟩ := Rate.exists_sigmaOneRate_eq hd hx
  have hsep := fun y hy hyx => dotProduct_sub_nonneg_of_min hd hx hxs hz (y := y) hy hzx hyx hJ
  have hexp (θ : Fin d → ℝ) := lintegral_exp_dotProduct_qrLog hd (hG.transpose hd) hVm hV hdet0 t θ
  simp only [logDiagExponent] at hexp
  set k := (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) with hkdef
  let l := ScalarMultifractal.qrDrift d hd
  let φ : Fin d → ℝ := fun i => (z i - l i) / k
  have hφ0 : ∑ i, φ i = 0 := by
    simp only [φ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hz, Rate.sum_qrDrift hd, sub_zero, zero_div]
  have hcost : φ ⬝ᵥ l + k / 2 * (φ ⬝ᵥ φ - (∑ i, φ i) ^ 2 / d) - φ ⬝ᵥ z =
      -sigmaOneRate hd x hx := by
    rw [hJ, hφ0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, φ]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = -((z i - l i) ^ 2 / (2 * k))
    field_simp
    ring
  have hqm : Measurable fun ω => qrLog (V t ω) (hdet0 t ω) := measurable_qrLog (hVm t) _
  have hm : Measurable fun ω => φ ⬝ᵥ qrLog (V t ω) (hdet0 t ω) :=
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hqm).const_mul _
  have hS : ∀ ω ∈ {ω | normRate t (V t ω)ᵀ ≤ x},
      (φ ⬝ᵥ z) * t ≤ φ ⬝ᵥ qrLog (V t ω) (hdet0 t ω) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := sup_qrLog_le_log_matrixOpNorm (hdet0 t ω)
    have hω' : normRate t (V t ω)ᵀ ≤ x := hω
    rw [normRate_transpose_eq ht h0] at hω'
    have h2 : 2 * Real.log (matrixOpNorm (V t ω)) ≤ (x + 1) * t := (div_le_iff₀ ht').1 (by linarith)
    set y := qrLog (V t ω) (hdet0 t ω)
    have hy0 : ∑ i, y i = 0 := qrLog_mem_sumZero _ _ (by rw [hdet, abs_one])
    have hy : ∑ i, y i / t = 0 := by rw [← Finset.sum_div, hy0, zero_div]
    have h3 := hsep (fun i => y i / t) hy (by
      have h : Finset.univ.sup' Finset.univ_nonempty (fun i => y i / t) ≤ (x + 1) / 2 := by
        refine Finset.sup'_le _ _ fun i _ => (div_le_iff₀ ht').2 ?_
        linarith [Finset.le_sup' y (Finset.mem_univ i)]
      linarith)
    have h4 : φ ⬝ᵥ y - (φ ⬝ᵥ z) * t = t / k * ∑ i, (z i - l i) * (y i / t - z i) := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, φ]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have h5 : 0 ≤ φ ⬝ᵥ y - (φ ⬝ᵥ z) * t := h4 ▸ mul_nonneg (by positivity) h3
    linarith
  calc P {ω | normRate t (brownianSL hG t ω) ≤ x} ≤ P {ω | normRate t (V t ω)ᵀ ≤ x} := by
        refine measure_mono_ae ?_
        filter_upwards [hFV t] with ω hω h
        rw [← hω]
        exact h
    _ ≤ _ := measure_le_exp_mul_lintegral hm.aemeasurable hS
    _ = _ := by
        rw [hexp φ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hcost]
        congr 2
        ring

/-- The upper bound for closed sets: if `c ≤ J` on `C ∩ [-1, ∞)`, then
`P[Z_t ∈ C] ≤ K e^{-c t}` for every `t > 0`. -/
theorem exists_measure_normRate_mem_le [NeZero d] (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {C : Set ℝ} (hC : IsClosed C) {c : ℝ}
    (hc : ∀ (x : ℝ) (hx : -1 ≤ x), x ∈ C → c ≤ sigmaOneRate hd x hx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ≥0, 0 < t → P {ω | normRate t (brownianSL hG t ω) ∈ C} ≤
      ENNReal.ofReal (K * Real.exp (-c * t)) := by
  have hxs : -1 ≤ -(2 / ((d : ℝ) + 2)) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [neg_le_neg_iff, div_le_one (by linarith)]
    linarith
  set xs := -(2 / ((d : ℝ) + 2)) with hxsdef
  have hmono {a : ℝ} (ha : c ≤ a) (t : ℝ≥0) : Real.exp (-a * t) ≤ Real.exp (-c * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ha) t.coe_nonneg)
  obtain ⟨V, -, -, hdet, hFV⟩ := exists_transpose_version hd hG
  have h₁ (t : ℝ≥0) (ht : 0 < t) : P {ω | normRate t (brownianSL hG t ω) ∈ C ∩ Set.Icc (-1) xs} ≤
      ENNReal.ofReal (Real.exp (-c * t)) := by
    rcases (C ∩ Set.Icc (-1) xs).eq_empty_or_nonempty with he | hne
    · simp only [he, Set.mem_empty_iff_false, Set.ofPred_false, measure_empty, zero_le]
    have hK : IsCompact (C ∩ Set.Icc (-1) xs) := isCompact_Icc.inter_left hC
    obtain ⟨hmC, hm1, hms⟩ := hK.sSup_mem hne
    refine (measure_mono fun ω hω => ?_).trans ((measure_normRate_le_le hd hG hm1 hms ht).trans
      (ENNReal.ofReal_le_ofReal (hmono (hc _ hm1 hmC) t)))
    exact le_csSup hK.bddAbove hω
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ≥0, 0 < t →
      P {ω | normRate t (brownianSL hG t ω) ∈ C ∩ Set.Ici xs} ≤
        ENNReal.ofReal (K * Real.exp (-c * t)) := by
    rcases (C ∩ Set.Ici xs).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, fun t _ => ?_⟩
      simp only [he, Set.mem_empty_iff_false, Set.ofPred_false, measure_empty, zero_le]
    have hbdd : BddBelow (C ∩ Set.Ici xs) := ⟨xs, fun _ h => h.2⟩
    obtain ⟨hmC, hms⟩ := (hC.inter isClosed_Ici).csInf_mem hne hbdd
    obtain ⟨K, hK0, hK⟩ := exists_measure_le_normRate_le hd hG hms
    refine ⟨K, hK0, fun t ht => (measure_mono fun ω hω => ?_).trans ((hK t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmono ?_ t) hK0)))⟩
    · exact csInf_le hbdd hω
    · rw [← Rate.sigmaOneRate_eq_quadratic hd (hxs.trans hms) hms]
      exact hc _ _ hmC
  refine ⟨1 + K, by positivity, fun t ht => ?_⟩
  rw [add_mul, one_mul, ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add (h₁ t ht) (hK t ht)))
  filter_upwards [hFV t] with ω hω h
  have h1 : -1 ≤ normRate t (brownianSL hG t ω) := by
    rw [hω]
    exact neg_one_le_normRate_transpose ht (hdet t ω)
  rcases le_total (normRate t (brownianSL hG t ω)) xs with h2 | h2
  · exact Or.inl ⟨h, h1, h2⟩
  · exact Or.inr ⟨h, h2⟩

end ScalarMultifractal.SigmaOne.Law
