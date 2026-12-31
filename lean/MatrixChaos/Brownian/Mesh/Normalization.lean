module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.meshMean
public import MatrixChaos.Common.Euler.L2.Energy
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import MatrixChaos.Brownian.Mesh.IncrementLaw
import MatrixChaos.Brownian.Mesh.Remainder
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Triadic.Mart.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Centering the exponential factors

On a uniform mesh the normalized exponential is the Euler factor plus a centered correction.
Bounding the correction on a single unit-time Gaussian gives the uniform second-moment estimate.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Brownian.Mesh

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

private theorem matrixIntegral_meshExp [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) (N : ℕ) :
    matrixIntegral P (fun ω => exp (β • G (T / N) ω)) =
      meshMean P G β T N • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let t : ℝ≥0 := T / N
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  refine Triadic.matrixIntegral_eq_trace_smul_one_of_orthogonal
    (fun i j => (Triadic.memLp_gaussianExp_entry (hg.hasGaussianLaw_eval t) β i j
      ENNReal.one_ne_top).integrable le_rfl) ?_
  intro R hR
  have h := (identDistrib_brownian_eval (hG.conj hd hR) hG t).comp
    (Triadic.continuous_matrixExp.comp (continuous_id.const_smul β)).measurable
  change IdentDistrib (fun ω => exp (β • (R * G t ω * Rᵀ))) (fun ω => exp (β • G t ω)) P P at h
  have he (ω : Ω) : exp (β • (R * G t ω * Rᵀ)) = R * exp (β • G t ω) * Rᵀ := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using
      Triadic.matrixExp_orthogonalConj (A := β • G t ω) hR
  simpa only [he] using h

private theorem abs_meshRemainder_le {T t : ℝ≥0} (ht : t ≤ T)
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |(exp (Real.sqrt (t : ℝ) • A) - 1 - Real.sqrt (t : ℝ) • A) i j| ≤
      (t : ℝ) * Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm A) := by
  have hs : Real.sqrt (t : ℝ) ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt ht
  have hA := frobNorm_nonneg A
  have he : frobNorm A ≤ Real.exp (frobNorm A) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he₂ := pow_le_pow_left₀ hA he 2
  rw [← Real.exp_nat_mul] at he₂
  calc
    _ ≤ frobNorm (Real.sqrt (t : ℝ) • A) ^ 2 *
        Real.exp (frobNorm (Real.sqrt (t : ℝ) • A)) :=
      (abs_apply_le_frobNorm _ i j).trans (frobNorm_exp_sub_one_sub_le _)
    _ = (t : ℝ) * (frobNorm A ^ 2 * Real.exp (Real.sqrt (t : ℝ) * frobNorm A)) := by
      rw [frobNorm_smul_eq, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt t.coe_nonneg,
        mul_assoc]
    _ ≤ (t : ℝ) * (Real.exp (2 * frobNorm A) * Real.exp (Real.sqrt (T : ℝ) * frobNorm A)) := by
      gcongr
      exact he₂
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private theorem abs_meshEulerFactor_le {T t : ℝ≥0} (ht : t ≤ T)
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |(1 + Real.sqrt (t : ℝ) • A) i j| ≤
      (1 + Real.sqrt (T : ℝ)) * Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm A) := by
  have hs : Real.sqrt (t : ℝ) ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt ht
  have hA := frobNorm_nonneg A
  have he : frobNorm A ≤ Real.exp (frobNorm A) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hle : frobNorm A ≤ (Real.sqrt (T : ℝ) + 2) * frobNorm A :=
    le_mul_of_one_le_left hA (by linarith [Real.sqrt_nonneg (T : ℝ)])
  have hOne : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ ≤ |(1 : Matrix (Fin d) (Fin d) ℝ) i j| + |Real.sqrt (t : ℝ) * A i j| := abs_add_le _ _
    _ ≤ 1 + Real.sqrt (T : ℝ) * frobNorm A := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add hOne (mul_le_mul hs (abs_apply_le_frobNorm _ i j) (abs_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ (1 + Real.sqrt (T : ℝ)) * Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm A) := by
      rw [add_mul, one_mul]
      exact add_le_add (Real.one_le_exp (by positivity))
        (mul_le_mul_of_nonneg_left (he.trans (Real.exp_le_exp.mpr hle)) (Real.sqrt_nonneg _))

/-- The correction that turns an Euler factor into a normalized exponential factor. -/
@[expose] noncomputable def meshExpCorrection (m : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := m⁻¹ • exp A - 1 - A

private theorem abs_meshCorrection_le {m D : ℝ} {T t : ℝ≥0} (ht : t ≤ T) (hD : 0 ≤ D)
    (hm₀ : m ≠ 0) (hm : |m - 1| ≤ D * t) (hinv : |m⁻¹| ≤ 2) (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |meshExpCorrection m (Real.sqrt (t : ℝ) • A) i j| ≤
      (2 * (1 + D * (1 + Real.sqrt (T : ℝ)))) * t *
        Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm A) := by
  let B := Real.sqrt (t : ℝ) • A
  let W := Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm A)
  have he : meshExpCorrection m B i j =
      m⁻¹ * ((exp B - 1 - B) i j - (m - 1) * (1 + B) i j) := by
    have hmul := inv_mul_cancel₀ hm₀
    simp only [meshExpCorrection, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((1 : Matrix (Fin d) (Fin d) ℝ) i j + B i j) * hmul
  change |meshExpCorrection m B i j| ≤ 2 * (1 + D * (1 + Real.sqrt (T : ℝ))) * t * W
  rw [he, abs_mul]
  calc
    _ ≤ |m⁻¹| * (|(exp B - 1 - B) i j| + |m - 1| * |(1 + B) i j|) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [← sub_eq_add_neg, abs_neg, abs_mul] using
          abs_add_le ((exp B - 1 - B) i j) (-((m - 1) * (1 + B) i j))) (abs_nonneg _)
    _ ≤ 2 * ((t : ℝ) * W + (D * t) * ((1 + Real.sqrt (T : ℝ)) * W)) := by
      gcongr
      · exact abs_meshRemainder_le ht A i j
      · exact abs_meshEulerFactor_le ht A i j
    _ = _ := by ring

/-- The mesh mean `meshMean` of the Brownian mesh exponential is within `C·T/N` of `1`, with
`C = E exp((√T + 2)‖βG₁‖)`. -/
theorem meshMean_sub_one_le [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) (N : ℕ)
    (hW : Integrable (fun ω => Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm (β • G 1 ω))) P) :
    |meshMean P G β T N - 1| ≤
      (∫ ω, Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm (β • G 1 ω)) ∂P) *
        ((T / N : ℝ≥0) : ℝ) := by
  let t : ℝ≥0 := T / N
  let i : Fin d := ⟨0, by omega⟩
  let R := fun A : Matrix (Fin d) (Fin d) ℝ => (exp (β • A) - 1 - β • A) i i
  have hm : Measurable R :=
    (((Triadic.continuous_matrixExp.comp (continuous_id.const_smul β)).sub continuous_const).sub
      (continuous_id.const_smul β)).matrix_elem i i |>.measurable
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  have hExp := (Triadic.memLp_gaussianExp_entry (hg.hasGaussianLaw_eval t) β i i
    ENNReal.one_ne_top).integrable le_rfl
  have hLin := (((hG.cov t).1 i i).1.integrable one_le_two).const_mul β
  have hmean := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i)
    (matrixIntegral_meshExp hd hG β T N)
  have he : (∫ ω, exp (β • G t ω) i i ∂P) = meshMean P G β T N := by
    simpa only [matrixIntegral, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] using hmean
  have hint : Integrable (fun ω => R (G t ω)) P := by
    simpa only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Pi.sub_def] using (hExp.sub (integrable_const 1)).sub hLin
  have hR : (∫ ω, R (G t ω) ∂P) = meshMean P G β T N - 1 := by
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    calc
      _ = (∫ ω, exp (β • G t ω) i i - 1 ∂P) - ∫ ω, β * G t ω i i ∂P :=
        integral_sub (hExp.sub (integrable_const 1)) hLin
      _ = _ := by
        rw [integral_sub hExp (integrable_const 1), integral_const_mul, ((hG.cov t).1 i i).2,
          mul_zero, sub_zero, integral_const, probReal_univ, one_smul, he]
  have hlaw := (identDistrib_brownian_sqrt_smul hG t).comp hm
  let F := fun ω => R (Real.sqrt (t : ℝ) • G 1 ω)
  have hF : Integrable F P := hlaw.integrable_snd hint
  have hFlaw : (∫ ω, R (G t ω) ∂P) = ∫ ω, F ω ∂P := hlaw.integral_eq
  have ht : t ≤ T := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [t]
    · exact div_le_self zero_le (by exact_mod_cast hN)
  rw [← hR, hFlaw, mul_comm, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hF.abs (hW.const_mul (t : ℝ)) fun ω => ?_)
  dsimp only [F, R]
  rw [smul_comm β]
  exact abs_meshRemainder_le ht (β • G 1 ω) i i

theorem continuous_meshExpCorrection (m : ℝ) :
    Continuous (meshExpCorrection m : Matrix (Fin d) (Fin d) ℝ → _) :=
  ((Triadic.continuous_matrixExp.const_smul m⁻¹).sub continuous_const).sub continuous_id

private theorem integral_meshExpCorrection [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) (N : ℕ)
    (hm : meshMean P G β T N ≠ 0) (i j : Fin d) :
    (∫ ω, meshExpCorrection (meshMean P G β T N) (β • G (T / N) ω) i j ∂P) = 0 := by
  let t : ℝ≥0 := T / N
  let m := meshMean P G β T N
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  have hExp := (Triadic.memLp_gaussianExp_entry (hg.hasGaussianLaw_eval t) β i j
    ENNReal.one_ne_top).integrable le_rfl
  have hLin := (((hG.cov t).1 i j).1.integrable one_le_two).const_mul β
  have hmean := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
    (matrixIntegral_meshExp hd hG β T N)
  have he : (∫ ω, exp (β • G t ω) i j ∂P) = m * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simpa only [matrixIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using hmean
  simp only [meshExpCorrection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (∫ ω, m⁻¹ * exp (β • G t ω) i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j ∂P) -
           ∫ ω, β * G t ω i j ∂P :=
      integral_sub ((hExp.const_mul m⁻¹).sub (integrable_const _)) hLin
    _ = _ := by
      rw [integral_sub (hExp.const_mul m⁻¹) (integrable_const _), integral_const_mul, he,
        ← mul_assoc, inv_mul_cancel₀ hm, integral_const, probReal_univ, one_smul, one_mul,
        sub_self, integral_const_mul, ((hG.cov t).1 i j).2, mul_zero, sub_zero]

/-- At sufficiently fine uniform meshes the normalization is nonzero and the corrections
are centered and square integrable, with energy of order the squared step length. -/
theorem exists_meshExpCorrection (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, ∀ᶠ N in (atTop : Filter ℕ), meshMean P G β T N ≠ 0 ∧
      ∀ {a b : ℝ≥0}, a ≤ b → b - a = T / N →
        let K := fun ω => meshExpCorrection (meshMean P G β T N) (β • (G b ω - G a ω))
        (∀ i j, MemLp (fun ω => K ω i j) 2 P) ∧
          (∀ i j, ∫ ω, K ω i j ∂P = 0) ∧ EulerL2.energy P K ≤ C * ((b : ℝ) - a) ^ 2 := by
  let := hG.gaussian.isProbabilityMeasure
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  let X := fun ω => β • G 1 ω
  have hX : HasGaussianLaw X P := (hg.smul fun _ => β).hasGaussianLaw_eval 1
  let c := Real.sqrt (T : ℝ) + 2
  let W := fun ω => Real.exp (c * frobNorm (X ω))
  have hW : Integrable W P := hX.integrable_exp_frobNorm c
  have hW_sq : Integrable (fun ω => W ω ^ 2) P := by
    have he (ω : Ω) : W ω ^ 2 = Real.exp ((2 * c) * frobNorm (X ω)) := by
      simp only [W, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    simpa only [he] using hX.integrable_exp_frobNorm (2 * c)
  have hW₂ : MemLp W 2 P := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).2 hW_sq
  let D := ∫ ω, W ω ∂P
  have hD : 0 ≤ D := integral_nonneg fun _ => Real.exp_nonneg _
  let A := 2 * (1 + D * (1 + Real.sqrt (T : ℝ)))
  let C₀ := A ^ 2 * ∫ ω, W ω ^ 2 ∂P
  have htend : Tendsto (fun N : ℕ => D * ((T / N : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast, mul_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).const_mul D
  refine ⟨(d : ℝ) ^ 2 * C₀, ?_⟩
  filter_upwards [htend.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℕ)] with N hN hN₀
  let t : ℝ≥0 := T / N
  let m := meshMean P G β T N
  have ht : t ≤ T := div_le_self zero_le (by exact_mod_cast hN₀)
  have hm : |m - 1| ≤ D * t := meshMean_sub_one_le hd hG β T N hW
  have hm₁ : (1 / 2 : ℝ) ≤ m := by linarith [(abs_le.mp hm).1]
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm₁
  have hi : |m⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hm₀.le), inv_eq_one_div, div_le_iff₀ hm₀]
    linarith
  refine ⟨hm₀.ne', fun {a b} hab hδ => ?_⟩
  let U := fun ω => G b ω - G a ω
  let K := fun ω => meshExpCorrection m (β • U ω)
  let F := fun ω => meshExpCorrection m (Real.sqrt (t : ℝ) • X ω)
  have hstep : IdentDistrib U (G t) P P := by
    change IdentDistrib U (G (T / N)) P P
    rw [← hδ]
    exact identDistrib_brownian_increment hG hab
  have hKlaw (i j : Fin d) : IdentDistrib (fun ω => K ω i j) (fun ω => F ω i j) P P := by
    have H := (hstep.trans (identDistrib_brownian_sqrt_smul hG t)).comp
      (((continuous_meshExpCorrection m).comp (continuous_id.const_smul β)).matrix_elem i j).measurable
    change IdentDistrib (fun ω => K ω i j)
      (fun ω => meshExpCorrection m (β • (Real.sqrt (t : ℝ) • G 1 ω)) i j) P P at H
    simpa only [smul_comm β (Real.sqrt (t : ℝ))] using H
  have hmF (i j : Fin d) : MemLp (fun ω => F ω i j) 2 P := by
    refine (hW₂.const_mul (A * t)).mono' (hKlaw i j).aemeasurable_snd.aestronglyMeasurable ?_
    exact .of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_meshCorrection_le ht hD hm₀.ne' hm hi (X ω) i j
  have hmK (i j : Fin d) : MemLp (fun ω => K ω i j) 2 P := (hKlaw i j).symm.memLp_snd (hmF i j)
  refine ⟨hmK, fun i j => ?_, ?_⟩
  · have H := hstep.comp (((continuous_meshExpCorrection m).comp
      (continuous_id.const_smul β)).matrix_elem i j).measurable
    exact H.integral_eq.trans (integral_meshExpCorrection hd hG β T N hm₀.ne' i j)
  · have hentry (i j : Fin d) : (∫ ω, K ω i j ^ 2 ∂P) ≤ C₀ * (t : ℝ) ^ 2 := by
      rw [(hKlaw i j).sq.integral_eq]
      calc
        _ ≤ ∫ ω, (A * (t : ℝ)) ^ 2 * W ω ^ 2 ∂P := by
          refine integral_mono (hmF i j).integrable_sq (hW_sq.const_mul _) fun ω => ?_
          rw [← mul_pow, ← sq_abs (F ω i j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_meshCorrection_le ht hD hm₀.ne' hm hi (X ω) i j) 2
        _ = _ := by rw [integral_const_mul]; dsimp only [C₀]; ring
    change EulerL2.energy P K ≤ _
    rw [EulerL2.energy_eq_sum hmK, ← NNReal.coe_sub hab, hδ]
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C₀ * (t : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MatrixChaos.Brownian.Mesh
