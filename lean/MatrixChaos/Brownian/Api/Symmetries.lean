module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MatrixChaos.Common.Gaussian.Isotropy
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Symmetries and scaling of matrix Brownian motion

Orthogonal conjugation and transposition preserve the isotropic covariance tensor.
Rescaling time by `c > 0` rescales the covariance by `c`, which is canceled by the
square of the amplitude factor `c ^ (-1 / 2)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {R : Matrix (Fin d) (Fin d) ℝ}

private theorem brownian_isoTensor_scale (a : ℝ) :
    isoTensor d (a * σS2) (a * σΩ2) = fun i j k l => a * isoTensor d σS2 σΩ2 i j k l := by
  funext i j k l
  simp only [isoTensor, lambdaS, lambdaOmega, div_eq_mul_inv]
  ring

private theorem brownian_linear_image (hG : IsSlBrownian P G σS2 σΩ2)
    (L : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ))
    (htrace : ∀ t ω, (Matrix.of (L (G t ω))).trace = 0)
    (hcov : ∀ t, HasCov P (fun ω => Matrix.of (L (G t ω)))
      (fun i j k l => (t : ℝ) * isoTensor d σS2 σΩ2 i j k l)) :
    IsSlBrownian P (fun t ω => Matrix.of (L (G t ω))) σS2 σΩ2 where
  measurable t := L.measurable.comp (hG.measurable t)
  continuous ω := L.continuous.comp (hG.continuous ω)
  zero := hG.zero.mono fun ω hω => by rw [hω]; exact L.map_zero
  traceless := htrace
  gaussian := IsGaussianProcess.comp_left (fun _ => L) hG.gaussian
  indepIncrements := HasIndepIncrements.map L hG.indepIncrements
  cov := hcov

/-- Orthogonal conjugation preserves Brownian motion on `sl(d)` and its covariance parameters. -/
theorem IsSlBrownian.conj (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsSlBrownian P (fun t ω => R * G t ω * Rᵀ) σS2 σΩ2 := by
  have := hG.gaussian.isProbabilityMeasure
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M => R * Matrix.of M * Rᵀ
      map_add' := fun M N => by
        change R * (Matrix.of M + Matrix.of N) * Rᵀ = _
        rw [mul_add, add_mul]
        rfl
      map_smul' := fun a M => by
        change R * (a • Matrix.of M) * Rᵀ = _
        rw [mul_smul_comm, smul_mul_assoc]
        rfl
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  refine brownian_linear_image hG L (fun t ω => ?_) (fun t => ?_)
  · change (R * G t ω * Rᵀ).trace = 0
    rw [trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR, one_mul, hG.traceless]
  · have h : HasCov P (G t) (isoTensor d ((t : ℝ) * σS2) ((t : ℝ) * σΩ2)) := by
      simpa only [brownian_isoTensor_scale] using hG.cov t
    change HasCov P (fun ω => R * G t ω * Rᵀ) _
    simpa only [brownian_isoTensor_scale] using h.conj_isoTensor hd hR

/-- Transposition preserves Brownian motion on `sl(d)` and its covariance parameters. -/
theorem IsSlBrownian.transpose (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) :
    IsSlBrownian P (fun t ω => (G t ω)ᵀ) σS2 σΩ2 := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M => (Matrix.of M)ᵀ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_transpose }
  refine brownian_linear_image hG L (fun t ω => ?_) (fun t => ?_)
  · change (G t ω)ᵀ.trace = 0
    rw [trace_transpose, hG.traceless]
  · have h : HasCov P (G t) (isoTensor d ((t : ℝ) * σS2) ((t : ℝ) * σΩ2)) := by
      simpa only [brownian_isoTensor_scale] using hG.cov t
    change HasCov P (fun ω => (G t ω)ᵀ) _
    simpa only [brownian_isoTensor_scale] using h.transpose_isoTensor hd

/-- Brownian scaling for a positive time-change factor. -/
theorem IsSlBrownian.timeChange (hG : IsSlBrownian P G σS2 σΩ2) {c : ℝ≥0} (hc : 0 < c) :
    IsSlBrownian P (fun t ω => (c : ℝ) ^ (-(1 / 2 : ℝ)) • G (c * t) ω) σS2 σΩ2 := by
  let a := (c : ℝ) ^ (-(1 / 2 : ℝ))
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  refine ⟨fun t => (hG.measurable (c * t)).const_smul a,
    fun ω => ((hG.continuous ω).comp (continuous_const.mul continuous_id)).const_smul a,
    ?_, fun t ω => by rw [trace_smul, hG.traceless, smul_zero],
    (hg.comp_right (c * ·)).smul (fun _ => a), ?_, ?_⟩
  · simpa only [mul_zero] using hG.zero.mono (fun ω hω => show a • G 0 ω = 0 by rw [hω, smul_zero])
  · exact fun n t ht =>
      (hG.indepIncrements.smul a) n (fun i => c * t i) (fun _ _ hij => mul_le_mul_of_nonneg_left (ht hij) (zero_le : (0 : ℝ≥0) ≤ c))
  · intro t
    change HasCov P (fun ω => a • G (c * t) ω) _
    refine ⟨fun i j => ⟨((hG.cov (c * t)).1 i j).1.const_mul a, ?_⟩, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul, ((hG.cov (c * t)).1 i j).2,
        mul_zero]
    · have ha : a ^ 2 * (c : ℝ) = 1 := by
        have hc' : (0 : ℝ) < c := hc
        dsimp only [a]
        rw [← Real.rpow_mul_natCast c.coe_nonneg]
        norm_num
        rw [Real.rpow_neg_one, inv_mul_cancel₀ hc'.ne']
      funext i j k l
      have h := congrFun (congrFun (congrFun (congrFun (hG.cov (c * t)).2 i) j) k) l
      change (∫ ω, G (c * t) ω i j * G (c * t) ω k l ∂P) = _ at h
      change (∫ ω, (a • G (c * t) ω) i j * (a • G (c * t) ω) k l ∂P) = _
      simp only [Matrix.smul_apply, smul_eq_mul]
      calc
        _ = ∫ ω, a ^ 2 * (G (c * t) ω i j * G (c * t) ω k l) ∂P := by
          apply integral_congr_ae
          exact .of_forall fun _ => by ring
        _ = _ := by
          rw [integral_const_mul, h, NNReal.coe_mul, ← mul_assoc, ← mul_assoc, ha, one_mul]

end MatrixChaos
