module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.matrixIntegral
import MatrixChaos.Frozen.matrixIntegral_brownianSL
import MatrixChaos.Frozen.matrixIntegral_column_of_hasCov_chat
import MatrixChaos.Frozen.transpose_brownianSL
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.MomentsQ.SmallTime
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.Moments2.Products
import MatrixChaos.Lengths.Gen.Generator
import MatrixChaos.Tensor.Gaussian.SecondMoments
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Small-time expansion for a column of matrix Brownian motion -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal
open TopologicalSpace

namespace MatrixChaos

local instance (d : ℕ) : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

local instance (d : ℕ) : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))

private theorem angular_dot_self_nonneg (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem angular_euclid_sq (v : Fin d → ℝ) : euclidNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (angular_dot_self_nonneg v)

private theorem angular_euclid_nonneg (v : Fin d → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

private theorem angular_euclid_mulVec_le (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    euclidNorm (A *ᵥ v) ≤ frobNorm A * euclidNorm v := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_nonneg (frobNorm_nonneg _) (angular_euclid_nonneg _)) ?_
  rw [mul_pow, angular_euclid_sq, angular_euclid_sq, frobNorm_sq_eq_sum_entries]
  simp only [dotProduct, ← sq, Matrix.mulVec]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v

private theorem angular_measurable_mulVec {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (v : Fin d → ℝ) : Measurable (fun ω => A ω *ᵥ v) := by
  refine measurable_pi_iff.mpr fun i => ?_
  change Measurable (fun ω => ∑ j, A ω i j * v j)
  exact Finset.measurable_sum Finset.univ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul_const (v j)

private theorem angular_euclid_measurable : Measurable (euclidNorm (d := d)) := by
  apply Real.continuous_sqrt.measurable.comp
  change Measurable (fun v : Fin d → ℝ => ∑ i, v i * v i)
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_pi_apply i).mul (measurable_pi_apply i)

private theorem angular_transpose_euler_limit (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProd (fun t ω => G t ω)
      (uniformPartition s (2 ^ n))) atTop (leftBrownian hG 1 s) := by
  simpa only [eulerProduct_eq_eulerProd, one_smul] using (leftBrownian_spec hG 1 s).1

private theorem angular_abs_coord_le (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ euclidNorm v := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (angular_euclid_nonneg _) ?_
  rw [sq_abs, angular_euclid_sq, sq]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Second-order small-time expansion of the matrix Brownian motion `𝐅 = brownianSL`
(`sections/06-pf-brownian.tex`, the small-time expansion of `𝐅`, Proposition 2.5): for `d ≥ 2` and an `SL`-Brownian
driver `G` with covariance parameters `(1/2, 1/2)`, there is a constant `C ≥ 0`, uniform in `s` (it is produced from
`d` and the isotropic covariance tensor of `G` alone), such that for every `0 ≤ s ≤ 1` the residual `𝐅_s - 1 - G_s`
has integrable squared Frobenius norm and `∫ ‖𝐅_s - 1 - G_s‖_F² ≤ C s²`. -/
theorem integral_frobNorm_brownianSL_sub_one_sub_sq_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s ≤ 1 →
      Integrable (fun ω => frobNorm (brownianSL hG s ω - 1 - G s ω) ^ 2) P ∧
        (∫ ω, frobNorm (brownianSL hG s ω - 1 - G s ω) ^ 2 ∂P) ≤ C * (s : ℝ) ^ 2 := by
  obtain ⟨hGt, ht⟩ := transpose_brownianSL hd hG
  let c : ℝ := ⨆ (i) (j) (k) (l), |isoTensor d (1 / 2) (1 / 2) i j k l|
  obtain ⟨C, hC, HC⟩ := IsEulerDriver.integral_frobNorm_sq_limit_sub_one_sub_le
    (Ω := Ω) c 1
  refine ⟨C, hC, fun s hs => ?_⟩
  have hg := hGt.isEulerDriver 1 s
  simp only [one_pow, one_mul, one_smul] at hg
  obtain ⟨hi, hI⟩ := HC hs hg (angular_transpose_euler_limit hGt s)
  have he : (fun ω => frobNorm (brownianSL hG s ω - 1 - G s ω) ^ 2) =ᵐ[P]
      fun ω => frobNorm (leftBrownian hGt 1 s ω - 1 - (G s ω)ᵀ) ^ 2 := by
    filter_upwards [ht s] with ω hw
    rw [← hw, ← transpose_one (n := Fin d), ← transpose_sub, ← transpose_sub,
      Noise.noise_frobNorm_transpose, transpose_one]
  exact ⟨hi.congr he.symm, (integral_congr_ae he).le.trans hI⟩

/-- Increment bound for the matrix Brownian motion `𝐅 = brownianSL`
(`sections/06-pf-brownian.tex`, the small-time expansion of `𝐅`, Proposition 2.5): for `d ≥ 2`, an `SL`-Brownian
driver `G` with covariance parameters `(1/2, 1/2)` and an exponent `q ≥ 2`, there is a constant `C ≥ 0`, uniform in
`s` (it is produced from `d`, `q` and the isotropic covariance tensor of `G` alone), such that for every `0 ≤ s ≤ 1`
the `q`-th power of `‖𝐅_s - 1‖_F` is integrable and `∫ ‖𝐅_s - 1‖_F^q ≤ C s^{q/2}`. -/
theorem integral_frobNorm_brownianSL_sub_one_rpow_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s ≤ 1 →
      Integrable (fun ω => frobNorm (brownianSL hG s ω - 1) ^ q) P ∧
        (∫ ω, frobNorm (brownianSL hG s ω - 1) ^ q ∂P) ≤ C * (s : ℝ) ^ (q / 2) := by
  obtain ⟨hGt, ht⟩ := transpose_brownianSL hd hG
  let c : ℝ := ⨆ (i) (j) (k) (l), |isoTensor d (1 / 2) (1 / 2) i j k l|
  obtain ⟨C, hC, HC⟩ := IsEulerDriver.integral_frobNorm_rpow_limit_sub_one_le
    (Ω := Ω) q hq c 1
  refine ⟨C, hC, fun s hs => ?_⟩
  have hg := hGt.isEulerDriver 1 s
  simp only [one_pow, one_mul, one_smul] at hg
  obtain ⟨hi, hI⟩ := HC hs hg (angular_transpose_euler_limit hGt s)
  have he : (fun ω => frobNorm (brownianSL hG s ω - 1) ^ q) =ᵐ[P]
      fun ω => frobNorm (leftBrownian hGt 1 s ω - 1) ^ q := by
    filter_upwards [ht s] with ω hw
    rw [← hw, ← transpose_one (n := Fin d), ← transpose_sub, Noise.noise_frobNorm_transpose, transpose_one]
  exact ⟨hi.congr he.symm, (integral_congr_ae he).le.trans hI⟩

omit [IsProbabilityMeasure P] in
private theorem angular_column_sq_bound {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : Measurable X) (h₂ : Integrable (fun ω => frobNorm (X ω) ^ 2) P)
    (ξ : Fin d → ℝ) (i : Fin d) :
    MemLp (fun ω => (X ω *ᵥ ξ) i) 2 P ∧
      (∫ ω, (X ω *ᵥ ξ) i ^ 2 ∂P) ≤ (∫ ω, frobNorm (X ω) ^ 2 ∂P) * euclidNorm ξ ^ 2 := by
  have hm := (measurable_pi_apply i).comp (angular_measurable_mulVec hX ξ)
  have hb (ω : Ω) : (X ω *ᵥ ξ) i ^ 2 ≤ frobNorm (X ω) ^ 2 * euclidNorm ξ ^ 2 := by
    rw [← mul_pow]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((angular_abs_coord_le (X ω *ᵥ ξ) i).trans (angular_euclid_mulVec_le _ _)) 2
  have hi : Integrable (fun ω => (X ω *ᵥ ξ) i ^ 2) P :=
    (h₂.mul_const (euclidNorm ξ ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono hi (h₂.mul_const _) hb

private theorem angular_sqrt_cube (s : ℝ≥0) :
    (Real.sqrt (s : ℝ)) ^ 3 = (s : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul s.coe_nonneg]
  norm_num

/-- The linear term of a column increment has zero mean. -/
theorem integral_mulVec_brownianSL_sub_eq_zero (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (s : ℝ≥0) (ξ : Fin d → ℝ) :
    Integrable (fun ω => ((brownianSL hG s ω - 1) *ᵥ ξ : Fin d → ℝ)) P ∧
      (∫ ω, (brownianSL hG s ω - 1) *ᵥ ξ ∂P) = 0 := by
  obtain ⟨hI, heq⟩ := matrixIntegral_brownianSL hd hG s
  have hentry (i j : Fin d) : Integrable (fun ω => (brownianSL hG s ω - 1) i j * ξ j) P :=
    ((hI i j).sub (integrable_const _)).mul_const _
  have hcol (i : Fin d) : Integrable (fun ω => ((brownianSL hG s ω - 1) *ᵥ ξ) i) P :=
    integrable_finsetSum Finset.univ fun j _ => hentry i j
  refine ⟨Integrable.of_eval hcol, ?_⟩
  ext i
  rw [eval_integral hcol]
  change (∫ ω, ∑ j, (brownianSL hG s ω - 1) i j * ξ j ∂P) = 0
  rw [integral_finsetSum Finset.univ fun j _ => hentry i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hmean := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) heq
  change (∫ ω, brownianSL hG s ω i j ∂P) = _ at hmean
  simp only [Matrix.sub_apply, integral_mul_const, integral_sub (hI i j) (integrable_const _),
    integral_const, probReal_univ, one_smul, hmean, sub_self, zero_mul]


omit [IsProbabilityMeasure P] in
private theorem angular_integral_product_bound {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) {a b : ℝ} (ha : (∫ ω, f ω ^ 2 ∂P) ≤ a)
    (hb : (∫ ω, g ω ^ 2 ∂P) ≤ b) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt a * Real.sqrt b := by
  have h := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at h
  exact ((abs_integral_le_integral_abs (f := fun ω => f ω * g ω)).trans (by
    simp only [abs_mul]
    exact h)).trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem angular_driver_column_cov (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s : ℝ≥0) (ξ : Fin d → ℝ) (i j : Fin d) :
    (∫ ω, (G s ω *ᵥ ξ) i * (G s ω *ᵥ ξ) j ∂P) =
      (s : ℝ) * ((1 / (((d : ℝ) - 1) * (d + 2))) •
        ((((d : ℝ) + 1) * (ξ ⬝ᵥ ξ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (2 : ℝ) • vecMulVec ξ ξ)) i j := by
  by_cases hs : s = 0
  · subst s
    simp only [NNReal.coe_zero, zero_mul]
    exact integral_eq_zero_of_ae (hG.zero.mono fun ω hw => by simp [hw])
  let a := Real.sqrt (s : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.mpr hs))
  have ha₂ : a ^ 2 = (s : ℝ) := Real.sq_sqrt s.coe_nonneg
  have hs₁ : a⁻¹ ^ 2 * (s : ℝ) = 1 := by rw [← ha₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]
  have hcov : HasCov P (fun ω => a⁻¹ • G s ω) (chat d) := by
    simpa only [hs₁, one_mul, chat] using Lengths.hasCov_brownian_smul hG a⁻¹ s
  have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j)
    (matrixIntegral_column_of_hasCov_chat hd hcov ξ)
  change (∫ ω, ((a⁻¹ • G s ω) *ᵥ ξ) i * ((a⁻¹ • G s ω) *ᵥ ξ) j ∂P) = _ at h
  simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul] at h
  simp_rw [show ∀ x y : ℝ, a⁻¹ * x * (a⁻¹ * y) = a⁻¹ ^ 2 * (x * y) from
    fun x y => by ring, integral_const_mul] at h
  rw [← h]
  calc
    _ = ((s : ℝ) * a⁻¹ ^ 2) * (∫ ω, (G s ω *ᵥ ξ) i * (G s ω *ᵥ ξ) j ∂P) := by
      rw [mul_comm (s : ℝ), hs₁, one_mul]
    _ = _ := by ring

/-- The covariance of a column increment, entrywise, up to order `s ^ (3 / 2)`. -/
theorem abs_integral_vecMulVec_brownianSL_sub_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ≥0), s ≤ 1 → ∀ (ξ : Fin d → ℝ) (i j : Fin d),
      let Δ := fun ω => (brownianSL hG s ω - 1) *ᵥ ξ
      Integrable (fun ω => vecMulVec (Δ ω) (Δ ω) i j) P ∧
        |matrixIntegral P (fun ω => vecMulVec (Δ ω) (Δ ω)) i j -
          (s : ℝ) * ((1 / (((d : ℝ) - 1) * (d + 2))) •
            ((((d : ℝ) + 1) * (ξ ⬝ᵥ ξ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
              (2 : ℝ) • vecMulVec ξ ξ)) i j| ≤
          K * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm ξ ^ 2 := by
  obtain ⟨C, hC, HC⟩ := integral_frobNorm_brownianSL_sub_one_rpow_le hd hG 2 le_rfl
  obtain ⟨D, hD, HD⟩ := integral_frobNorm_brownianSL_sub_one_sub_sq_le hd hG
  refine ⟨2 * Real.sqrt C * Real.sqrt D + D, by positivity, ?_⟩
  intro s hs ξ i j
  let A := fun ω => brownianSL hG s ω - 1
  let R := fun ω => A ω - G s ω
  let X := fun k ω => (A ω *ᵥ ξ) k
  let Y := fun k ω => (G s ω *ᵥ ξ) k
  let Z := fun k ω => (R ω *ᵥ ξ) k
  have hZ (k : Fin d) (ω : Ω) : Z k ω = X k ω - Y k ω := by
    simp only [Z, X, Y, R, sub_mulVec, Pi.sub_apply]
  have hX₂ := HC s hs
  norm_num only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hX₂
  have hZ₂ := HD s hs
  have hmA : Measurable A := (brownianSL hG s).measurable.sub measurable_const
  have hmR : Measurable R := hmA.sub (hG.measurable s)
  let n := euclidNorm ξ
  have hn : 0 ≤ n := angular_euclid_nonneg _
  have hx (k : Fin d) := angular_column_sq_bound hmA hX₂.1 ξ k
  have hz (k : Fin d) := angular_column_sq_bound hmR hZ₂.1 ξ k
  have hx' (k : Fin d) : (∫ ω, X k ω ^ 2 ∂P) ≤ C * s * n ^ 2 :=
    (hx k).2.trans (mul_le_mul_of_nonneg_right hX₂.2 (sq_nonneg _))
  have hz' (k : Fin d) : (∫ ω, Z k ω ^ 2 ∂P) ≤ D * (s : ℝ) ^ 2 * n ^ 2 :=
    (hz k).2.trans (mul_le_mul_of_nonneg_right hZ₂.2 (sq_nonneg _))
  have hxi (k : Fin d) : MemLp (X k) 2 P := (hx k).1
  have hzi (k : Fin d) : MemLp (Z k) 2 P := (hz k).1
  have hq₁ := (hxi i).integrable_mul (hzi j)
  have hq₂ := (hzi i).integrable_mul (hxi j)
  have hq₃ := (hzi i).integrable_mul (hzi j)
  have hxx := (hxi i).integrable_mul (hxi j)
  have hyy := (Tensor.memLp_mulVec_of_hasCov (hG.cov s) ξ i).integrable_mul
    (Tensor.memLp_mulVec_of_hasCov (hG.cov s) ξ j)
  refine ⟨hxx, ?_⟩
  change |(∫ ω, X i ω * X j ω ∂P) - _| ≤ _
  rw [← angular_driver_column_cov hd hG s ξ i j]
  have hdiff : (∫ ω, X i ω * X j ω - Y i ω * Y j ω ∂P) =
      (∫ ω, X i ω * X j ω ∂P) - (∫ ω, Y i ω * Y j ω ∂P) := integral_sub hxx hyy
  rw [← hdiff]
  have he (ω : Ω) : X i ω * X j ω - Y i ω * Y j ω =
      X i ω * Z j ω + Z i ω * X j ω - Z i ω * Z j ω := by simp only [hZ]; ring
  simp_rw [he]
  have hsum : (∫ ω, X i ω * Z j ω + Z i ω * X j ω - Z i ω * Z j ω ∂P) =
      (∫ ω, X i ω * Z j ω ∂P) + (∫ ω, Z i ω * X j ω ∂P) -
      (∫ ω, Z i ω * Z j ω ∂P) :=
    (integral_sub (hq₁.add hq₂) hq₃).trans
      (congrArg (· - (∫ ω, Z i ω * Z j ω ∂P)) (integral_add hq₁ hq₂))
  rw [hsum]
  let τ := Real.sqrt (s : ℝ)
  have hτ : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ₁ : τ ≤ 1 := Real.sqrt_le_one.mpr (NNReal.coe_le_coe.2 hs)
  have hτ₂ : τ ^ 2 = s := Real.sq_sqrt s.coe_nonneg
  have hτ₃ : τ ^ 3 = (s : ℝ) ^ ((3 : ℝ) / 2) := angular_sqrt_cube _
  have hxa : Real.sqrt (C * s * n ^ 2) = Real.sqrt C * τ * n := by
    rw [Real.sqrt_mul (mul_nonneg hC s.coe_nonneg), Real.sqrt_mul hC, Real.sqrt_sq hn]
  have hza : Real.sqrt (D * (s : ℝ) ^ 2 * n ^ 2) = Real.sqrt D * (s : ℝ) * n := by
    rw [Real.sqrt_mul (mul_nonneg hD (sq_nonneg _)), Real.sqrt_mul hD,
      Real.sqrt_sq s.coe_nonneg, Real.sqrt_sq hn]
  have h₁ := angular_integral_product_bound (hxi i) (hzi j) (hx' i) (hz' j)
  have h₂ := angular_integral_product_bound (hzi i) (hxi j) (hz' i) (hx' j)
  have h₃ := angular_integral_product_bound (hzi i) (hzi j) (hz' i) (hz' j)
  rw [hxa, hza] at h₁ h₂
  rw [hza] at h₃
  have hτ₄ : (s : ℝ) ^ 2 ≤ τ ^ 3 := by
    rw [← hτ₂, ← pow_mul]
    exact pow_le_pow_of_le_one hτ hτ₁ (by decide)
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  rw [← hτ₃, show Real.sqrt D * (s : ℝ) * n * (Real.sqrt D * (s : ℝ) * n) =
      D * (s : ℝ) ^ 2 * n ^ 2 by
    calc
      _ = (Real.sqrt D) ^ 2 * (s : ℝ) ^ 2 * n ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hD]]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτ₄ hD) (sq_nonneg n))).trans_eq ?_
  rw [← hτ₂]
  ring

omit [IsProbabilityMeasure P] in
private theorem angular_integral_column_rpow_le {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (ξ : Fin d → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hi : Integrable (fun ω => frobNorm (A ω) ^ q) P) :
    Integrable (fun ω => euclidNorm (A ω *ᵥ ξ) ^ q) P ∧
      (∫ ω, euclidNorm (A ω *ᵥ ξ) ^ q ∂P) ≤
        (∫ ω, frobNorm (A ω) ^ q ∂P) * euclidNorm ξ ^ q := by
  let f : Ω → ℝ := fun ω => euclidNorm (A ω *ᵥ ξ) ^ q
  let g : Ω → ℝ := fun ω => frobNorm (A ω) ^ q * euclidNorm ξ ^ q
  have hm : Measurable f :=
    (angular_euclid_measurable.comp (angular_measurable_mulVec hA ξ)).pow_const q
  have H (ω : Ω) : f ω ≤ g ω := by
    change euclidNorm (A ω *ᵥ ξ) ^ q ≤ frobNorm (A ω) ^ q * euclidNorm ξ ^ q
    rw [← Real.mul_rpow (frobNorm_nonneg _) (angular_euclid_nonneg _)]
    exact Real.rpow_le_rpow (angular_euclid_nonneg _) (angular_euclid_mulVec_le _ _) hq
  have hg : Integrable g P := hi.mul_const _
  have hf : Integrable f P := hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (show 0 ≤ f ω from Real.rpow_nonneg (angular_euclid_nonneg _) _)]
    exact H ω)
  refine ⟨hf, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono hf hg H

/-- Moments of the size of a column increment. -/
theorem integral_euclidNorm_mulVec_brownianSL_sub_rpow_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (q : ℝ) (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ≥0), s ≤ 1 → ∀ ξ : Fin d → ℝ,
      Integrable (fun ω => euclidNorm ((brownianSL hG s ω - 1) *ᵥ ξ) ^ q) P ∧
        (∫ ω, euclidNorm ((brownianSL hG s ω - 1) *ᵥ ξ) ^ q ∂P) ≤
          K * (s : ℝ) ^ (q / 2) * euclidNorm ξ ^ q := by
  obtain ⟨K, hK, HK⟩ := integral_frobNorm_brownianSL_sub_one_rpow_le hd hG q hq
  refine ⟨K, hK, fun s hs ξ => ?_⟩
  obtain ⟨hi, hI⟩ := HK s hs
  have hm : Measurable (fun ω => brownianSL hG s ω - 1) :=
    (brownianSL hG s).measurable.sub measurable_const
  obtain ⟨hδ, hδI⟩ := angular_integral_column_rpow_le hm ξ q (by linarith) hi
  exact ⟨hδ, hδI.trans (mul_le_mul_of_nonneg_right hI (Real.rpow_nonneg (angular_euclid_nonneg _) _))⟩

private theorem angular_abs_dot (v w : Fin d → ℝ) :
    |v ⬝ᵥ w| ≤ euclidNorm v * euclidNorm w := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_nonneg (angular_euclid_nonneg _) (angular_euclid_nonneg _)) ?_
  rw [sq_abs, mul_pow, angular_euclid_sq, angular_euclid_sq]
  simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

private theorem angular_abs_entry (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |M i j| ≤ frobNorm M := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (frobNorm_nonneg _) ?_
  rw [sq_abs, frobNorm_sq_eq_sum_entries]
  exact (Finset.single_le_sum (f := fun b => M i b ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, M a b ^ 2)
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (M a b)) (Finset.mem_univ i))

private theorem angular_integral_remainder_bound
    {E r S : Ω → ℝ} {a b W C₃ : ℝ} (hW : 0 ≤ W)
    (hr : ∀ ω, 0 ≤ r ω) (hrm : Measurable r)
    (hE : AEStronglyMeasurable E P) (hS : MemLp S 2 P) (hSn : ∀ ω, 0 ≤ S ω)
    (hb : (∫ ω, S ω ^ 2 ∂P) ≤ b)
    (hri : Integrable (fun ω => r ω ^ 6) P)
    (ha : (∫ ω, r ω ^ 6 ∂P) ≤ a)
    (hlocal : ∀ ω, r ω ≤ 1 / 2 → |E ω| ≤ C₃ * r ω ^ 3)
    (hglobal : ∀ᵐ ω ∂P, |E ω| ≤ W * S ω) :
    Integrable E P ∧ |∫ ω, E ω ∂P| ≤ (|C₃| + 8 * W * Real.sqrt b) * Real.sqrt a := by
  have hcube₂ : (fun ω => (r ω ^ 3) ^ 2) = fun ω => r ω ^ 6 := funext fun ω => by ring
  have hcube : MemLp (fun ω => r ω ^ 3) 2 P :=
    (memLp_two_iff_integrable_sq (hrm.pow_const 3).aestronglyMeasurable).2 (hcube₂ ▸ hri)
  have hcubeb : (∫ ω, (r ω ^ 3) ^ 2 ∂P) ≤ a := by rw [hcube₂]; exact ha
  have hcubemean := angular_integral_product_bound hcube (memLp_const (1 : ℝ)) hcubeb
    (by simp : (∫ _ : Ω, (1 : ℝ) ^ 2 ∂P) ≤ 1)
  simp only [mul_one, Real.sqrt_one] at hcubemean
  have hprod := angular_integral_product_bound hS hcube hb hcubeb
  have hi : Integrable E P := (hS.integrable (by norm_num)).const_mul W |>.mono' hE
    (by simpa only [Real.norm_eq_abs] using hglobal)
  have hc : Integrable (fun ω => |C₃| * r ω ^ 3) P :=
    (hcube.integrable (by norm_num)).const_mul _
  have ht : Integrable (fun ω => (8 * W) * (S ω * r ω ^ 3)) P :=
    (hS.integrable_mul hcube).const_mul _
  refine ⟨hi, (abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs (hc.add ht) ?_)).trans ?_⟩
  · filter_upwards [hglobal] with ω hw
    have hrt := pow_nonneg (hr ω) 3
    by_cases h : r ω ≤ 1 / 2
    · exact ((hlocal ω h).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hrt)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (hSn ω) hrt)))
    · have hlarge : 1 ≤ 8 * r ω ^ 3 := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_of_not_ge h) 3
        norm_num at hpow
        linarith
      calc
        |E ω| ≤ W * S ω := hw
        _ ≤ W * S ω * (8 * r ω ^ 3) :=
          le_mul_of_one_le_right (mul_nonneg hW (hSn ω)) hlarge
        _ = (8 * W) * (S ω * r ω ^ 3) := by ring
        _ ≤ |C₃| * r ω ^ 3 + (8 * W) * (S ω * r ω ^ 3) :=
          le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hrt)
  · have hadd : (∫ ω, |C₃| * r ω ^ 3 + (8 * W) * (S ω * r ω ^ 3) ∂P) =
        |C₃| * (∫ ω, r ω ^ 3 ∂P) + (8 * W) * (∫ ω, S ω * r ω ^ 3 ∂P) :=
      (integral_add hc ht).trans (by rw [integral_const_mul, integral_const_mul])
    change (∫ ω, |C₃| * r ω ^ 3 + (8 * W) * (S ω * r ω ^ 3) ∂P) ≤ _
    rw [hadd]
    refine (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcubemean) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hprod) (by positivity))).trans_eq ?_
    ring

private theorem angular_integral_weight_square_le {r : Ω → ℝ} (hr : Measurable r)
    {w : Ω → ℝ} (hw : MemLp w 2 P) {a b c : ℝ}
    (h₂ : Integrable (fun ω => r ω ^ 2) P) (h₂' : (∫ ω, r ω ^ 2 ∂P) ≤ a)
    (h₄ : Integrable (fun ω => r ω ^ 4) P) (h₄' : (∫ ω, r ω ^ 4 ∂P) ≤ b)
    (hw' : (∫ ω, w ω ^ 2 ∂P) ≤ c) :
    MemLp (fun ω => w ω + 2 + r ω + r ω ^ 2) 2 P ∧
      (∫ ω, (w ω + 2 + r ω + r ω ^ 2) ^ 2 ∂P) ≤ 4 * (c + 4 + a + b) := by
  have h₄eq : (fun ω => (r ω ^ 2) ^ 2) = fun ω => r ω ^ 4 := funext fun ω => by ring
  have hm₂ := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).2 h₂
  have hm₄ := (memLp_two_iff_integrable_sq (hr.pow_const 2).aestronglyMeasurable).2 (h₄eq ▸ h₄)
  have hm : MemLp (fun ω => w ω + 2 + r ω + r ω ^ 2) 2 P :=
    ((hw.add (memLp_const (2 : ℝ))).add hm₂).add hm₄
  have hconst : Integrable (fun _ : Ω => (4 : ℝ)) P := integrable_const 4
  have hwa : Integrable (fun ω => w ω ^ 2 + 4 + r ω ^ 2) P :=
    (hw.integrable_sq.add hconst).add h₂
  have hg : Integrable (fun ω => 4 * (w ω ^ 2 + 4 + r ω ^ 2 + r ω ^ 4)) P :=
    (hwa.add h₄).const_mul _
  refine ⟨hm, (integral_mono hm.integrable_sq hg fun ω => ?_).trans ?_⟩
  · generalize w ω = x
    generalize r ω = y
    nlinarith only [sq_nonneg (x - 2), sq_nonneg (x - y), sq_nonneg (x - y ^ 2),
      sq_nonneg (2 - y), sq_nonneg (2 - y ^ 2), sq_nonneg (y - y ^ 2)]
  · have hs : (∫ ω, w ω ^ 2 + 4 + r ω ^ 2 ∂P) =
        (∫ ω, w ω ^ 2 + 4 ∂P) + (∫ ω, r ω ^ 2 ∂P) :=
      integral_add (hw.integrable_sq.add hconst) h₂
    rw [integral_const_mul, integral_add hwa h₄, hs, integral_add hw.integrable_sq hconst,
      integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hw' le_rfl) h₂') h₄') (by norm_num)

private theorem angular_log_weight (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {ξ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) (q : ℝ) (s : ℝ≥0) (hs : s ≤ 1) :
    let w := fun ω => euclidNorm (brownianSL hG s ω *ᵥ ξ) ^ q +
      euclidNorm (brownianSL hG s ω *ᵥ ξ) ^ (-q)
    MemLp w 2 P ∧
      (∫ ω, w ω ^ 2 ∂P) ≤
        2 * (Real.exp |chatAExp d (2 * q)| + Real.exp |chatAExp d (2 * -q)|) := by
  intro w
  let r := fun ω => euclidNorm (brownianSL hG s ω *ᵥ ξ)
  have hr : Measurable r := angular_euclid_measurable.comp
    (angular_measurable_mulVec (brownianSL hG s).measurable ξ)
  have hm (p : ℝ) : MemLp (fun ω => r ω ^ p) 2 P ∧
      (∫ ω, (r ω ^ p) ^ 2 ∂P) ≤ Real.exp |chatAExp d (2 * p)| := by
    have he : (fun ω => (r ω ^ p) ^ 2) = fun ω => r ω ^ (2 * p) := by
      funext ω
      simpa only [Nat.cast_ofNat, mul_comm p] using
        (Real.rpow_mul_natCast (angular_euclid_nonneg _) p 2).symm
    obtain ⟨hi, hI⟩ := (hasLaw_log_norm_brownianSL hd hG hξ s).2 (2 * p)
    have hsq : Integrable (fun ω => (r ω ^ p) ^ 2) P := he.symm ▸ hi
    refine ⟨(memLp_two_iff_integrable_sq (hr.pow_const p).aestronglyMeasurable).2 hsq, ?_⟩
    rw [he, show (∫ ω, r ω ^ (2 * p) ∂P) = _ from hI]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg).trans
      (mul_le_of_le_one_right (abs_nonneg _) (NNReal.coe_le_coe.2 hs))
  have hw : MemLp w 2 P := (hm q).1.add (hm (-q)).1
  have ha : Integrable (fun ω => (r ω ^ q) ^ 2 + (r ω ^ (-q)) ^ 2) P :=
    (hm q).1.integrable_sq.add (hm (-q)).1.integrable_sq
  refine ⟨hw, (integral_mono hw.integrable_sq (ha.const_mul 2) fun ω => ?_).trans ?_⟩
  · change (r ω ^ q + r ω ^ (-q)) ^ 2 ≤ _
    exact add_sq_le
  · rw [integral_const_mul, integral_add (hm q).1.integrable_sq (hm (-q)).1.integrable_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add (hm q).2 (hm (-q)).2) (by norm_num)

private theorem angular_unit (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) : euclidNorm ξ = 1 := by
  rw [euclidNorm, hξ, Real.sqrt_one]

private theorem angular_column_nonzero (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s : ℝ≥0) (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) :
    ∀ᵐ ω ∂P, brownianSL hG s ω *ᵥ ξ ≠ 0 := by
  obtain ⟨Y, hY⟩ := exists_isContinuousVersion_brownianSL hG
  filter_upwards [det_brownianSL hd hG hY, hY.2.2 s] with ω hdet hEq
  intro h
  have hy : (Y s ω).det ≠ 0 := by rw [hdet s]; exact one_ne_zero
  have hzero := eq_zero_of_mulVec_eq_zero hy (hEq.symm ▸ h)
  simp only [hzero, zero_dotProduct, zero_ne_one] at hξ

private theorem angular_column_power_small (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ≥0), s ≤ 1 → ∀ ξ : Fin d → ℝ, ξ ⬝ᵥ ξ = 1 →
      let r := fun ω => euclidNorm ((brownianSL hG s ω - 1) *ᵥ ξ)
      Integrable (fun ω => r ω ^ n) P ∧
        (∫ ω, r ω ^ n ∂P) ≤ C * (s : ℝ) ^ ((n : ℝ) / 2) := by
  obtain ⟨C, hC, HC⟩ := integral_euclidNorm_mulVec_brownianSL_sub_rpow_le hd hG n
    (by exact_mod_cast hn)
  refine ⟨C, hC, fun s hs ξ hξ => ?_⟩
  simpa only [angular_unit ξ hξ, Real.rpow_natCast, one_pow, mul_one] using HC s hs ξ

private theorem angular_quadratic_eq_sum (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, M i j * (v i * v j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem angular_cov_contract (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1)
    (M : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    let A : Matrix (Fin d) (Fin d) ℝ := (1 / (((d : ℝ) - 1) * (d + 2))) •
      ((((d : ℝ) + 1) * (ξ ⬝ᵥ ξ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        (2 : ℝ) • vecMulVec ξ ξ)
    (∑ i, ∑ j, M i j * (s * A i j)) / 2 =
      s * ((((d : ℝ) + 1) * M.trace - 2 * (ξ ⬝ᵥ (M *ᵥ ξ))) /
        (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2))) := by
  intro A
  let c := (1 : ℝ) / (((d : ℝ) - 1) * (d + 2))
  have hA (i j : Fin d) : M i j * (s * A i j) =
      (s * c * ((d : ℝ) + 1)) * (if i = j then M i j else 0) -
        (s * c * 2) * (M i j * (ξ i * ξ j)) := by
    simp only [A, c, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, hξ, mul_one, vecMulVec_apply, one_apply]
    split_ifs <;> ring
  simp only [hA, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    trace, diag_apply, angular_quadratic_eq_sum]
  rw [show (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)) =
    2 * (((d : ℝ) - 1) * ((d : ℝ) + 2)) by ring]
  simp only [c, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem angular_quadratic_expectation (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ≥0), s ≤ 1 → ∀ (ξ : Fin d → ℝ), ξ ⬝ᵥ ξ = 1 →
      ∀ M : Matrix (Fin d) (Fin d) ℝ,
      let Δ := fun ω => (brownianSL hG s ω - 1) *ᵥ ξ
      let g := fun ω => (Δ ω ⬝ᵥ (M *ᵥ Δ ω)) / 2
      Integrable g P ∧
        |(∫ ω, g ω ∂P) -
          s * ((((d : ℝ) + 1) * M.trace - 2 * (ξ ⬝ᵥ (M *ᵥ ξ))) /
            (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)))| ≤
          K * frobNorm M * (s : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨K, hK, HK⟩ := abs_integral_vecMulVec_brownianSL_sub_le hd hG
  refine ⟨(d : ℝ) ^ 2 * K / 2, by positivity, ?_⟩
  intro s hs ξ hξ M Δ g
  let A : Matrix (Fin d) (Fin d) ℝ := (1 / (((d : ℝ) - 1) * (d + 2))) •
    ((((d : ℝ) + 1) * (ξ ⬝ᵥ ξ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (2 : ℝ) • vecMulVec ξ ξ)
  let p := fun i j ω => Δ ω i * Δ ω j
  let E := fun i j => (∫ ω, p i j ω ∂P) - (s : ℝ) * A i j
  have hp (i j : Fin d) : Integrable (p i j) P := (HK s hs ξ i j).1
  have hE (i j : Fin d) : |E i j| ≤ K * (s : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa only [angular_unit ξ hξ, one_pow, mul_one, E, p, Δ, A, matrixIntegral, of_apply, vecMulVec_apply]
      using (HK s hs ξ i j).2
  have hterm (i j : Fin d) : Integrable (fun ω => M i j * p i j ω) P := (hp i j).const_mul _
  have hrow (i : Fin d) : Integrable (fun ω => ∑ j, M i j * p i j ω) P :=
    integrable_finsetSum Finset.univ fun j _ => hterm i j
  have hquad : Integrable (fun ω => ∑ i, ∑ j, M i j * p i j ω) P :=
    integrable_finsetSum Finset.univ fun i _ => hrow i
  have hg (ω : Ω) : g ω = (∑ i, ∑ j, M i j * p i j ω) / 2 :=
    congrArg (· / 2) (angular_quadratic_eq_sum M (Δ ω))
  refine ⟨(hquad.div_const 2).congr (ae_of_all _ fun ω => (hg ω).symm), ?_⟩
  have hint : (∫ ω, g ω ∂P) = (∑ i, ∑ j, M i j * (∫ ω, p i j ω ∂P)) / 2 := by
    simp_rw [hg]
    rw [integral_div, integral_finsetSum Finset.univ fun i _ => hrow i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => hterm i j]
    simp only [integral_const_mul]
  have htarget := angular_cov_contract ξ hξ M s
  change (∑ i, ∑ j, M i j * ((s : ℝ) * A i j)) / 2 = _ at htarget
  rw [hint, ← htarget, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have heq : (∑ i, ∑ j, M i j * (∫ ω, p i j ω ∂P)) -
      (∑ i, ∑ j, M i j * (s * A i j)) = ∑ i, ∑ j, M i j * E i j := by
    simp only [E, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  have hbound : |∑ i, ∑ j, M i j * E i j| ≤
      (d : ℝ) ^ 2 * (frobNorm M * (K * (s : ℝ) ^ ((3 : ℝ) / 2))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, frobNorm M * (K * (s : ℝ) ^ ((3 : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (angular_abs_entry M i j) (hE i j) (abs_nonneg _) (frobNorm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (div_le_div_of_nonneg_right hbound (by norm_num)).trans_eq (by ring)

omit [IsProbabilityMeasure P] in
private theorem angular_linear_expectation (L : Fin d → ℝ) {Δ : Ω → Fin d → ℝ}
    (hi : Integrable Δ P) (hmean : (∫ ω, Δ ω ∂P) = 0) :
    Integrable (fun ω => L ⬝ᵥ Δ ω) P ∧ (∫ ω, L ⬝ᵥ Δ ω ∂P) = 0 := by
  let B : (Fin d → ℝ) →L[ℝ] ℝ := ∑ i, L i • ContinuousLinearMap.proj i
  have hB (x : Fin d → ℝ) : B x = L ⬝ᵥ x := by
    simp only [B, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  simp_rw [← hB]
  exact ⟨B.integrable_comp hi, by rw [B.integral_comp_comm hi, hmean, map_zero]⟩

/-- Small-time expansion of `E f(𝐅_s ξ)` at a unit point `ξ`. -/
theorem exists_abs_integral_comp_mulVec_brownianSL_sub_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : (Fin d → ℝ) → ℝ) (ξ L : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (C₀ C₃ : ℝ),
      Measurable f → ξ ⬝ᵥ ξ = 1 →
      (∀ y, y ≠ 0 → |f y| ≤ C₀ * (euclidNorm y ^ q + euclidNorm y ^ (-q))) →
      (∀ Δ, euclidNorm Δ ≤ 1 / 2 →
        |f (ξ + Δ) - f ξ - L ⬝ᵥ Δ - Δ ⬝ᵥ (M *ᵥ Δ) / 2| ≤ C₃ * euclidNorm Δ ^ 3) →
      ∀ s : ℝ≥0, s ≤ 1 →
        Integrable (fun ω => f (brownianSL hG s ω *ᵥ ξ)) P ∧
        |∫ ω, f (brownianSL hG s ω *ᵥ ξ) ∂P - f ξ -
            s * ((((d : ℝ) + 1) * M.trace - 2 * (ξ ⬝ᵥ (M *ᵥ ξ))) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)))| ≤
          K * (|C₀| + |C₃| + euclidNorm L + frobNorm M) * (s : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨A₂, hA₂, HA₂⟩ := angular_column_power_small hd hG 2 (by norm_num)
  obtain ⟨A₄, hA₄, HA₄⟩ := angular_column_power_small hd hG 4 (by norm_num)
  obtain ⟨A₆, hA₆, HA₆⟩ := angular_column_power_small hd hG 6 (by norm_num)
  obtain ⟨K, hK, HK⟩ := angular_quadratic_expectation hd hG
  let B := 2 * (Real.exp |chatAExp d (2 * q)| + Real.exp |chatAExp d (2 * -q)|)
  let D := 4 * (B + 4 + A₂ + A₄)
  refine ⟨(1 + 8 * Real.sqrt D) * Real.sqrt A₆ + K, by positivity, ?_⟩
  intro f ξ L M C₀ C₃ hf hξ hgrowth hTaylor s hs
  let y := fun ω => brownianSL hG s ω *ᵥ ξ
  let Δ := fun ω => (brownianSL hG s ω - 1) *ᵥ ξ
  let r := fun ω => euclidNorm (Δ ω)
  let g := fun ω => (Δ ω ⬝ᵥ (M *ᵥ Δ ω)) / 2
  let l := fun ω => L ⬝ᵥ Δ ω
  let E := fun ω => f (y ω) - f ξ - l ω - g ω
  let w := fun ω => euclidNorm (y ω) ^ q + euclidNorm (y ω) ^ (-q)
  let S := fun ω => w ω + 2 + r ω + r ω ^ 2
  let W := |C₀| + |C₃| + euclidNorm L + frobNorm M
  have hnL := angular_euclid_nonneg L
  have hnM := frobNorm_nonneg M
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hW₀ : |C₀| ≤ W := by dsimp only [W]; linarith only [hnL, hnM, abs_nonneg C₃]
  have hW₃ : |C₃| ≤ W := by dsimp only [W]; linarith only [hnL, hnM, abs_nonneg C₀]
  have hWL : euclidNorm L ≤ W := by dsimp only [W]; linarith only [hnM, abs_nonneg C₀, abs_nonneg C₃]
  have hWM : frobNorm M ≤ W := by dsimp only [W]; linarith only [hnL, abs_nonneg C₀, abs_nonneg C₃]
  have hr (ω : Ω) : 0 ≤ r ω := angular_euclid_nonneg _
  have hw (ω : Ω) : 0 ≤ w ω :=
    add_nonneg (Real.rpow_nonneg (angular_euclid_nonneg _) _) (Real.rpow_nonneg (angular_euclid_nonneg _) _)
  have hy : Measurable y := angular_measurable_mulVec (brownianSL hG s).measurable ξ
  have hΔ : Measurable Δ :=
    angular_measurable_mulVec ((brownianSL hG s).measurable.sub measurable_const) ξ
  have hrm : Measurable r := angular_euclid_measurable.comp hΔ
  have ⟨h₂, h₂'⟩ := HA₂ s hs ξ hξ
  have ⟨h₄, h₄'⟩ := HA₄ s hs ξ hξ
  have ⟨h₆, h₆'⟩ := HA₆ s hs ξ hξ
  have h₂b : (∫ ω, r ω ^ 2 ∂P) ≤ A₂ := h₂'.trans (mul_le_of_le_one_right hA₂ (by
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    exact NNReal.coe_le_coe.2 hs))
  have h₄b : (∫ ω, r ω ^ 4 ∂P) ≤ A₄ := h₄'.trans (mul_le_of_le_one_right hA₄ (by
    norm_num only [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
    exact pow_le_one₀ s.coe_nonneg (NNReal.coe_le_coe.2 hs)))
  have h₆b : (∫ ω, r ω ^ 6 ∂P) ≤ A₆ * (s : ℝ) ^ 3 := by
    simpa only [Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num, Real.rpow_ofNat] using h₆'
  obtain ⟨hwi, hwb⟩ := angular_log_weight hd hG hξ q s hs
  obtain ⟨hSi, hSb⟩ := angular_integral_weight_square_le hrm hwi h₂ h₂b h₄ h₄b hwb
  have hSn (ω : Ω) : 0 ≤ S ω :=
    add_nonneg (add_nonneg (add_nonneg (hw ω) (by norm_num)) (hr ω)) (sq_nonneg _)
  obtain ⟨hgi, hgb⟩ := HK s hs ξ hξ M
  have hgb' : |(∫ ω, g ω ∂P) -
      s * ((((d : ℝ) + 1) * M.trace - 2 * (ξ ⬝ᵥ (M *ᵥ ξ))) /
        (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)))| ≤
      K * frobNorm M * (s : ℝ) ^ ((3 : ℝ) / 2) := hgb
  obtain ⟨hli, hlI⟩ := angular_linear_expectation L
    (integral_mulVec_brownianSL_sub_eq_zero hd hG s ξ).1
    (integral_mulVec_brownianSL_sub_eq_zero hd hG s ξ).2
  have hEm : AEStronglyMeasurable E P :=
    (((hf.comp hy).aestronglyMeasurable.sub aestronglyMeasurable_const).sub hli.aestronglyMeasurable).sub
      hgi.aestronglyMeasurable
  have hlocal (ω : Ω) (hω : r ω ≤ 1 / 2) : |E ω| ≤ C₃ * r ω ^ 3 := by
    have he : ξ + Δ ω = y ω := by simp only [Δ, y, sub_mulVec, one_mulVec, add_sub_cancel]
    simpa only [he] using hTaylor (Δ ω) hω
  have hξ₀ : ξ ≠ 0 := by
    rintro rfl
    simp only [zero_dotProduct, zero_ne_one] at hξ
  have hfξ : |f ξ| ≤ W * 2 := by
    have h := hgrowth ξ hξ₀
    rw [angular_unit ξ hξ, Real.one_rpow, Real.one_rpow, one_add_one_eq_two] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hW₀) (by norm_num))
  have hglobal : ∀ᵐ ω ∂P, |E ω| ≤ W * S ω := by
    filter_upwards [angular_column_nonzero hd hG s ξ hξ] with ω hω
    have hfy : |f (y ω)| ≤ W * w ω :=
      (hgrowth _ hω).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hW₀) (hw ω))
    have hl : |l ω| ≤ W * r ω :=
      (angular_abs_dot _ _).trans (mul_le_mul_of_nonneg_right hWL (hr ω))
    have hq₀ : |Δ ω ⬝ᵥ (M *ᵥ Δ ω)| ≤ W * r ω ^ 2 := by
      refine (angular_abs_dot _ _).trans ((mul_le_mul_of_nonneg_left
        (angular_euclid_mulVec_le M _) (hr ω)).trans ?_)
      rw [mul_left_comm, ← sq]
      exact mul_le_mul_of_nonneg_right hWM (sq_nonneg _)
    have hq : |g ω| ≤ W * r ω ^ 2 := by
      change |(Δ ω ⬝ᵥ (M *ᵥ Δ ω)) / 2| ≤ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans hq₀
    calc
      |E ω| ≤ |f (y ω)| + |f ξ| + |l ω| + |g ω| :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ W * w ω + W * 2 + W * r ω + W * r ω ^ 2 :=
        add_le_add (add_le_add (add_le_add hfy hfξ) hl) hq
      _ = W * S ω := by dsimp only [S]; ring
  obtain ⟨hEi, hEb⟩ := angular_integral_remainder_bound hW hr hrm hEm hSi hSn hSb h₆ h₆b hlocal hglobal
  have hfi : Integrable (fun ω => f (y ω)) P :=
    (((hEi.add hgi).add hli).add (integrable_const (f ξ))).congr
      (ae_of_all _ fun ω => by change E ω + g ω + l ω + f ξ = _; dsimp only [E]; ring)
  refine ⟨hfi, ?_⟩
  have heI : (∫ ω, E ω ∂P) = (∫ ω, f (y ω) ∂P) - f ξ - (∫ ω, g ω ∂P) := by
    have hfc : Integrable (fun ω => f (y ω) - f ξ) P := hfi.sub (integrable_const _)
    have hfl : Integrable (fun ω => f (y ω) - f ξ - l ω) P := hfc.sub hli
    change (∫ ω, (f (y ω) - f ξ - l ω) - g ω ∂P) = _
    rw [integral_sub hfl hgi, integral_sub hfc hli, integral_sub hfi (integrable_const _),
      integral_const, probReal_univ, one_smul, hlI, sub_zero]
  have hrw : Real.sqrt (A₆ * (s : ℝ) ^ 3) =
      Real.sqrt A₆ * (s : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_mul hA₆, Real.sqrt_eq_rpow ((s : ℝ) ^ 3),
      ← Real.rpow_natCast, ← Real.rpow_mul s.coe_nonneg]
    norm_num
  rw [hrw] at hEb
  let m := (s : ℝ) * ((((d : ℝ) + 1) * M.trace - 2 * (ξ ⬝ᵥ (M *ᵥ ξ))) /
    (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)))
  change |(∫ ω, f (y ω) ∂P) - f ξ - m| ≤ _
  rw [show (∫ ω, f (y ω) ∂P) - f ξ - m =
    (∫ ω, E ω ∂P) + ((∫ ω, g ω ∂P) - m) by rw [heI]; ring]
  refine ((abs_add_le _ _).trans (add_le_add hEb hgb')).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hW₃ le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWM hK) (by positivity))).trans_eq ?_
  ring



end MatrixChaos
