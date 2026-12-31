module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.Defs.tensorC
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-! Proof of `MatrixChaos.exists_integral_frobNorm_rpow_leftBrownian_le`: Proposition 2.5(iii),
locally uniform bounds on `E|𝐇_t|_F^q` for every real `q`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

variable {σS2 σΩ2 : ℝ}

private theorem det_rpow_le_frobNorm_sq (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (d : ℝ) * |det A| ^ (2 / (d : ℝ)) ≤ frobNorm A ^ 2 := by
  let B := Aᴴ * A
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self A
  let e := hB.isHermitian.eigenvalues
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have he (i : Fin d) : 0 ≤ e i := hB.eigenvalues_nonneg i
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin d => (d : ℝ)⁻¹) e
    (fun _ _ => inv_nonneg.mpr hdR.le) (by simp [hdR.ne']) (fun i _ => he i)
  have hD : det B = ∏ i, e i := hB.isHermitian.det_eq_prod_eigenvalues
  have heDet : (∏ i, e i) = det A ^ 2 := by
    rw [← hD]
    simp only [B, det_mul, conjTranspose_eq_transpose_of_trivial, det_transpose, pow_two]
  have hTr : trace B = ∑ i, e i := hB.isHermitian.trace_eq_sum_eigenvalues
  have heTrace : (∑ i, e i) = frobNorm A ^ 2 := by
    rw [← hTr]
    change trace (Aᴴ * A) = Real.sqrt (trace (Aᵀ * A)) ^ 2
    rw [conjTranspose_eq_transpose_of_trivial, Real.sq_sqrt]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (A j i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => he i), ← Finset.mul_sum, heDet, heTrace,
    ← sq_abs (det A), ← Real.rpow_two |det A|, ← Real.rpow_mul (abs_nonneg _),
    ← div_eq_mul_inv] at ham
  rw [mul_comm (d : ℝ)]
  apply (le_div_iff₀ hdR).mp
  simpa only [div_eq_mul_inv, mul_comm (d : ℝ)⁻¹] using ham

private theorem frobNorm_rpow_eq_sq_rpow (A : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) :
    frobNorm A ^ q = (frobNorm A ^ (2 : ℕ)) ^ (q / 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (frobNorm_nonneg A)]
  congr 1
  ring

private theorem exists_leftBrownian_high_moment_bound (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {q : ℝ} (hq : 2 ≤ q)
    (T : ℝ≥0) :
    ∃ C : ℝ, ∀ t ≤ T, Integrable (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) P ∧
      ∫ ω, frobNorm (leftBrownian hG β t ω) ^ q ∂P ≤ C := by
  let k := q * (q - 1) / 2 * (β ^ 2 * tensorC σS2 σΩ2)
  have hk : 0 ≤ k := by
    have hc : 0 ≤ tensorC σS2 σΩ2 := add_nonneg hS hΩ
    have hq0 : 0 ≤ q := by linarith
    have hq1 : 0 ≤ q - 1 := by linarith
    exact mul_nonneg (div_nonneg (mul_nonneg hq0 hq1) (by norm_num))
      (mul_nonneg (sq_nonneg β) hc)
  refine ⟨(d : ℝ) ^ (q / 2) * Real.exp (k * T), fun t ht => ?_⟩
  have h := hG.integral_frobNorm_rpow_dyadicLimit_le hd β t hq (leftBrownian_spec hG β t).1
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr ht) hk)) (Real.rpow_nonneg (Nat.cast_nonneg d) _)

private theorem exists_leftBrownian_nonpos_moment_bound (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {q : ℝ} (hq : q ≤ 0) (T : ℝ≥0) :
    ∃ C : ℝ, ∀ t ≤ T, Integrable (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) P ∧
      ∫ ω, frobNorm (leftBrownian hG β t ω) ^ q ∂P ≤ C := by
  let k := β ^ 2 * tensorH σS2 σΩ2
  let b := (d : ℝ) * Real.exp (- (|k| * T))
  have hd' : 0 < d := (by decide : 0 < 2).trans_le hd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd'
  have hb : 0 < b := mul_pos hdR (Real.exp_pos _)
  refine ⟨b ^ (q / 2), fun t ht => ?_⟩
  have ha := Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1
  have hlow : (fun _ : Ω => b) ≤ᵐ[P] fun ω => frobNorm (leftBrownian hG β t ω) ^ (2 : ℕ) := by
    filter_upwards [ha] with ω hω
    calc
      b ≤ (d : ℝ) * Real.exp (-(k * t)) := by
        apply mul_le_mul_of_nonneg_left _ hdR.le
        rw [Real.exp_le_exp, neg_le_neg_iff]
        exact (mul_le_mul_of_nonneg_right (le_abs_self k) t.coe_nonneg).trans
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg k))
      _ = (d : ℝ) * |det (leftBrownian hG β t ω)| ^ (2 / (d : ℝ)) := by
        rw [hω, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2
        dsimp only [k]
        field_simp [hdR.ne']
      _ ≤ _ := det_rpow_le_frobNorm_sq hd' _
  have hle : (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) ≤ᵐ[P]
      fun _ => b ^ (q / 2) := by
    filter_upwards [hlow] with ω hω
    rw [frobNorm_rpow_eq_sq_rpow]
    exact Real.rpow_le_rpow_of_nonpos hb hω (by linarith)
  have hm : AEMeasurable (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) P := by
    have hr : (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) =
        fun ω => (frobNorm (leftBrownian hG β t ω) ^ (-q))⁻¹ := by
      funext ω
      rw [← Real.rpow_neg (frobNorm_nonneg _), neg_neg]
    rw [hr]
    exact ((continuous_frobNorm_rpow (neg_nonneg.mpr hq)).measurable.comp_aemeasurable
      (leftBrownian_spec hG β t).1.aemeasurable).inv
  have hconst : Integrable (fun _ : Ω => b ^ (q / 2)) P := integrable_const _
  have hi := hconst.mono' hm.aestronglyMeasurable (hle.mono fun ω hω => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (frobNorm_nonneg _) _)] using hω)
  exact ⟨hi, (integral_mono_ae hi hconst hle).trans_eq (by simp)⟩

/-- Proposition 2.5(iii): `sup_{t ≤ T} E[|𝐇_t|_F^q] < ∞` for all real `q` and `T < ∞`. -/
theorem exists_integral_frobNorm_rpow_leftBrownian_le (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (_hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β q : ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, ∀ t ≤ T, Integrable (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) P ∧
      ∫ ω, frobNorm (leftBrownian hG β t ω) ^ q ∂P ≤ C := by
  rcases le_or_gt q 0 with hq | hq
  · exact exists_leftBrownian_nonpos_moment_bound hd hG β hq T
  rcases le_or_gt 2 q with hq' | hq'
  · exact exists_leftBrownian_high_moment_bound hd hS hΩ hG β hq' T
  obtain ⟨C, hC⟩ := exists_leftBrownian_high_moment_bound hd hS hΩ hG β (q := 2) le_rfl T
  refine ⟨C ^ (q / 2), fun t ht => ?_⟩
  let f := fun ω => frobNorm (leftBrownian hG β t ω) ^ (2 : ℕ)
  have hf : Integrable f P := by simpa only [f, Real.rpow_two] using (hC t ht).1
  have hfC : ∫ ω, f ω ∂P ≤ C := by simpa only [f, Real.rpow_two] using (hC t ht).2
  have hf0 : ∀ ω, 0 ≤ f ω := fun _ => sq_nonneg _
  have hp0 : 0 ≤ q / 2 := by linarith
  have hp1 : q / 2 ≤ 1 := by linarith
  have hg : Continuous fun x : ℝ => x ^ (q / 2) :=
    continuous_id.rpow_const (fun _ => Or.inr hp0)
  have hfi : Integrable (fun ω => f ω ^ (q / 2)) P := by
    refine ((integrable_const (1 : ℝ)).add hf).mono'
      (hg.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf0 ω) _), Pi.add_apply]
    rcases le_or_gt (f ω) 1 with h | h
    · exact (Real.rpow_le_one (hf0 ω) h hp0).trans (le_add_of_nonneg_right (hf0 ω))
    · exact (Real.rpow_le_self_of_one_le h.le hp1).trans (le_add_of_nonneg_left zero_le_one)
  have hJ := (Real.concaveOn_rpow hp0 hp1).le_map_integral hg.continuousOn isClosed_Ici
    (ae_of_all _ hf0) hf hfi
  have hbound := hJ.trans (Real.rpow_le_rpow (integral_nonneg hf0) hfC hp0)
  simpa only [f, frobNorm_rpow_eq_sq_rpow _ q] using And.intro hfi hbound

end MatrixChaos.Provider
