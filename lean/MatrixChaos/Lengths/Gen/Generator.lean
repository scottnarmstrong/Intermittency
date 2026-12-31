module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.chatAExpK
public import MatrixChaos.Frozen.Defs.tensorAExp
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.identDistrib_transpose_brownianSL
import MatrixChaos.Frozen.transpose_brownianSL
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.SmallTime
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Lengths.Gen.Covariance
import MatrixChaos.Lengths.Gen.ExpectedTaylor
import MatrixChaos.Lengths.Gen.Moments
import MatrixChaos.Lengths.Gen.Taylor
import MatrixChaos.Tensor.Gaussian.SecondMoments
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small-time generators for lengths and volumes

The expansion uses the centered Euler limit minus the identity, the linear
Brownian term, and the second-moment bound on their difference.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos.Lengths

variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ}

/-- Matrices as plain arrays of entries. -/
abbrev Entries (d : ℕ) := Fin d → Fin d → ℝ

private def entryLinear (i j : Fin d) : Entries d →ₗ[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def imageCoord (v : Fin d → ℝ) (i : Fin d) :
    Entries d →ₗ[ℝ] ℝ :=
  ∑ j, v j • entryLinear i j

private noncomputable def imagePair (u v : Fin d → ℝ) : Entries d →ₗ[ℝ] ℝ :=
  ∑ i, u i • imageCoord v i

private theorem imageCoord_apply (v : Fin d → ℝ) (i : Fin d) (A : Entries d) :
    imageCoord v i A = (Matrix.of A *ᵥ v) i := by
  simp only [imageCoord, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, entryLinear,
    LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, of_apply, mul_comm]

private theorem imagePair_apply (u v : Fin d → ℝ) (A : Entries d) :
    imagePair u v A = u ⬝ᵥ (Matrix.of A *ᵥ v) := by
  simp only [imagePair, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    imageCoord_apply, dotProduct]

private noncomputable def volumeLinear (e : Fin k → Fin d → ℝ) (p : ℝ) :
    Entries d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (p • ∑ a, imagePair (e a) (e a))

noncomputable def volumeBilinear (e : Fin k → Fin d → ℝ) (p : ℝ) :
    Entries d →L[ℝ] Entries d →L[ℝ] ℝ :=
  let sqr := fun (L : Entries d →ₗ[ℝ] ℝ) => (LinearMap.mul ℝ ℝ).compl₁₂ L L
  let B := (p / 2) • (∑ a, ∑ i, sqr (imageCoord (e a) i)) -
    (p / 4) • (∑ a, ∑ b, sqr (imagePair (e a) (e b) + imagePair (e b) (e a))) +
    (p ^ 2 / 2) • sqr (∑ a, imagePair (e a) (e a))
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

private theorem volumeLinear_apply (e : Fin k → Fin d → ℝ) (p : ℝ) (A : Entries d) :
    volumeLinear e p A = p * ∑ a, e a ⬝ᵥ (Matrix.of A *ᵥ e a) := by
  simp only [volumeLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
    smul_eq_mul, LinearMap.sum_apply, imagePair_apply]

theorem volumeBilinear_apply_diag (e : Fin k → Fin d → ℝ) (p : ℝ) (A : Entries d) :
    let m := fun a b => e a ⬝ᵥ (Matrix.of A *ᵥ e b)
    volumeBilinear e p A A =
      (p / 2) * (∑ a, (Matrix.of A *ᵥ e a) ⬝ᵥ (Matrix.of A *ᵥ e a)) -
      (p / 4) * (∑ a, ∑ b, (m a b + m b a) ^ 2) + (p ^ 2 / 2) * (∑ a, m a a) ^ 2 := by
  simp only [volumeBilinear, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_eq_mul,
    imageCoord_apply, imagePair_apply, dotProduct, pow_two]

theorem norm_entries_le_frobNorm_of (x : Entries d) : ‖x‖ ≤ frobNorm (Matrix.of x) :=
  (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).mpr fun j =>
      abs_apply_le_frobNorm (Matrix.of x) i j

omit [IsProbabilityMeasure P] in
private theorem integral_clm_eq_zero (L : Entries d →L[ℝ] ℝ) {A : Ω → Entries d}
    (hI : ∀ i j, Integrable (fun ω => A ω i j) P) (hmean : ∀ i j, ∫ ω, A ω i j ∂P = 0) :
    ∫ ω, L (A ω) ∂P = 0 := by
  have hA : Integrable A P := Integrable.of_eval fun i => Integrable.of_eval fun j => hI i j
  have h0 : ∫ ω, A ω ∂P = 0 := by
    funext i j
    rw [eval_integral fun i => hA.eval i, eval_integral fun j => hI i j]
    exact hmean i j
  rw [L.integral_comp_comm hA, h0, map_zero]

private theorem tendstoInL2_eulerProd (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProd (fun u ω => β • G u ω) (uniformPartition t (2 ^ n)))
      atTop (leftBrownian hG β t) := by
  simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec hG β t).1

private theorem measurable_frobNorm_entries :
    Measurable fun x : Entries d => frobNorm (Matrix.of x) := by
  have h := continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one
  simp only [Real.rpow_one] at h
  exact h.measurable

private theorem aemeasurable_displacement (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) :
    AEMeasurable (fun ω => Matrix.of.symm (leftBrownian hG β t ω - 1)) P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (MeasurableSub₂ (Entries d))
  exact (leftBrownian_spec hG β t).1.aemeasurable.sub aemeasurable_const

/-- The even moments of the displacement `𝐇_t - 1` for `t ≤ 1`. -/
private theorem exists_displacement_moment_le (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      MemLp (fun ω => frobNorm (leftBrownian hG β t ω - 1) ^ n) 2 P ∧
        ∫ ω, frobNorm (leftBrownian hG β t ω - 1) ^ (2 * n) ∂P ≤ C * √(t : ℝ) ^ (2 * n) := by
  obtain ⟨C, hC, H⟩ := IsEulerDriver.integral_frobNorm_rpow_limit_sub_one_le (Ω := Ω) (d := d)
    ((2 * n : ℕ) : ℝ) (by exact_mod_cast (show 2 ≤ 2 * n by omega)) _ 1
  refine ⟨C, hC, fun t ht => ?_⟩
  have h := H ht (hG.isEulerDriver β t) (tendstoInL2_eulerProd hG β t)
  rw [show ((2 * n : ℕ) : ℝ) / 2 = n by push_cast; ring] at h
  simp only [Real.rpow_natCast] at h
  rw [pow_mul √(t : ℝ), Real.sq_sqrt t.coe_nonneg]
  refine ⟨(memLp_two_iff_integrable_sq ?_).2 ?_, h.2⟩
  · exact ((measurable_frobNorm_entries.comp_aemeasurable
      (aemeasurable_displacement hG β t)).pow_const n).aestronglyMeasurable
  · simpa only [← pow_mul, mul_comm n 2] using h.1

/-- Small-time expansion: if `f (1 + A)` has linear part `L` and quadratic part `B` with a cubic
remainder and `f (𝐇_t)` is bounded in `L²` for `t ≤ 1`, then
`E f(𝐇_t) = 1 + E B(βG_t, βG_t) + O(t^{3/2})`. -/
theorem exists_leftBrownian_observable_remainder_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (f : Entries d → ℝ) (L : Entries d →L[ℝ] ℝ)
    (B : Entries d →L[ℝ] Entries d →L[ℝ] ℝ)
    (hlocal : ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ x, frobNorm (Matrix.of x) < ε →
      |f x - 1 - L x - B x x| ≤ K * frobNorm (Matrix.of x) ^ 3)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let Z := fun ω => f (Matrix.of.symm (leftBrownian hG β t ω - 1))
      MemLp Z 2 P ∧ (∫ ω, Z ω ^ 2 ∂P) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let Z := fun ω => f (Matrix.of.symm (leftBrownian hG β t ω - 1))
      let Y := fun ω => Matrix.of.symm (β • G t ω)
      Integrable Z P ∧
        |(∫ ω, Z ω ∂P) - 1 - (∫ ω, B (Y ω) (Y ω) ∂P)| ≤ C * (t : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_displacement_moment_le hG β le_rfl
  obtain ⟨C₂, hC₂, H₂⟩ := exists_displacement_moment_le hG β one_le_two
  obtain ⟨C₃, hC₃, H₃⟩ := exists_displacement_moment_le hG β (n := 3) (by norm_num)
  obtain ⟨C₄, hC₄, H₄⟩ :=
    IsEulerDriver.integral_frobNorm_sq_limit_sub_one_sub_le (Ω := Ω) (d := d) _ 1
  obtain ⟨C₅, hC₅, H₅⟩ := hf
  obtain ⟨ε, K, hε, hK, hlocal⟩ := hlocal
  obtain ⟨C, hC, HC⟩ := exists_integral_quadratic_remainder_le (P := P) f
    (fun x => frobNorm (Matrix.of x)) L B hε hK hlocal
    (show 0 ≤ C₁ + C₂ + C₃ + C₄ + C₅ by positivity)
  refine ⟨C, hC, ?_⟩
  intro t ht Z Y
  have hτ : 0 ≤ √(t : ℝ) := Real.sqrt_nonneg _
  have hτ₁ : √(t : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast ht)
  have hX := aemeasurable_displacement hG β t
  have hY : AEMeasurable Y P := ((hG.measurable t).const_smul β).aemeasurable
  have h₁ := H₁ t ht
  simp only [pow_one, mul_one] at h₁
  have h₄ := H₄ ht (hG.isEulerDriver β t) (tendstoInL2_eulerProd hG β t)
  have hmean := hG.matrixIntegral_dyadicLimit hd β t (leftBrownian_spec hG β t).1
  have h := (HC hτ hτ₁ hX hY (fun _ => norm_entries_le_frobNorm_of _)
    (fun _ => norm_entries_le_frobNorm_of _) (H₅ t ht).1 ((H₅ t ht).2.trans (by linarith))
    h₁.1 (h₁.2.trans (by gcongr; linarith)) (H₂ t ht).1
    ((H₂ t ht).2.trans ((mul_le_of_le_one_right hC₂ (pow_le_one₀ hτ hτ₁)).trans (by linarith)))
    (H₃ t ht).1 ((H₃ t ht).2.trans (by gcongr; linarith))
    ((memLp_two_iff_integrable_sq (measurable_frobNorm_entries.comp_aemeasurable
      (hX.sub hY)).aestronglyMeasurable).2 h₄.1)
    (h₄.2.trans (by
      rw [show √(t : ℝ) ^ 4 = (√(t : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt t.coe_nonneg]
      gcongr
      linarith))
    (integral_clm_eq_zero L (fun i j => (hmean.1 i j).sub (integrable_const _)) fun i j => by
      have he : ∫ ω, leftBrownian hG β t ω i j ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
        congrFun (congrFun hmean.2.1 i) j
      refine (integral_sub (hmean.1 i j) (integrable_const _)).trans ?_
      rw [he, integral_const, probReal_univ, one_smul, sub_self])).2
  rw [show √(t : ℝ) ^ 3 = (t : ℝ) ^ (3 / 2 : ℝ) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul t.coe_nonneg]
    norm_num] at h
  exact ⟨(H₅ t ht).1.integrable (by norm_num), h⟩

/-- The expansion for a real power of a volume. -/
theorem exists_leftBrownian_volume_remainder_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (e : Fin k → Fin d → ℝ) (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let X := fun ω => wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ e a) ^ p
      let Y := fun ω => Matrix.of.symm (β • G t ω)
      Integrable X P ∧
        |(∫ ω, X ω ∂P) - 1 - (∫ ω, volumeBilinear e p (Y ω) (Y ω) ∂P)| ≤
          C * (t : ℝ) ^ (3 / 2 : ℝ) := by
  let f := fun A : Entries d => wedgeNorm (fun a => (1 + Matrix.of A) *ᵥ e a) ^ p
  have hf (t : ℝ≥0) (ω : Ω) : f (Matrix.of.symm (leftBrownian hG β t ω - 1)) =
      wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ e a) ^ p := by
    simp only [f, Equiv.apply_symm_apply, add_sub_cancel]
  obtain ⟨ε, K, hε, hK, h⟩ := wedgeNorm_rpow_one_add_cubic e he p
  have H := exists_leftBrownian_observable_remainder_le hd hG β f (volumeLinear e p)
    (volumeBilinear e p) ⟨ε, K, hε, hK, fun x hx => by
      rw [volumeLinear_apply, volumeBilinear_apply_diag]
      exact h _ hx⟩ (by
        simpa only [hf] using exists_wedgeNorm_rpow_leftBrownian_sq_le hd hG β p e he)
  simpa only [hf] using H

omit [IsProbabilityMeasure P] in
/-- `β G_t` has the isotropic covariance with parameters rescaled by `β² t`. -/
theorem hasCov_brownian_smul (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) :
    HasCov P (fun ω => β • G t ω) (isoTensor d (β ^ 2 * t * σS2) (β ^ 2 * t * σΩ2)) := by
  refine ⟨fun i j => ⟨(hG.cov t |>.1 i j).1.const_mul β, ?_⟩, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul, (hG.cov t |>.1 i j).2, mul_zero]
  · funext i j l m
    change (∫ ω, (β • G t ω) i j * (β • G t ω) l m ∂P) = _
    simp only [Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm β, integral_const_mul,
      Tensor.integral_entry_mul_of_hasCov (hG.cov t), pow_two]
    simp only [isoTensor, lambdaS, lambdaOmega]
    ring

private theorem tensorAExp_scale (s p : ℝ) :
    tensorAExp d (s * σS2) (s * σΩ2) p = s * tensorAExp d σS2 σΩ2 p := by
  simp only [tensorAExp, tensorA, tensorB, tensorC]
  ring

/-- Small-time generator of the length of a unit vector under the left Brownian
Euler limit, with an integrable real power and a remainder of order `t^(3/2)`. -/
theorem exists_integral_length_rpow_leftBrownian_generator_le
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (_hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let X := fun ω => euclidNorm (leftBrownian hG β t ω *ᵥ v) ^ p
      Integrable X P ∧
        |(∫ ω, X ω ∂P) - 1 - (t : ℝ) * (β ^ 2 * tensorAExp d σS2 σΩ2 p)| ≤
          C * (t : ℝ) ^ (3 / 2 : ℝ) := by
  let e : Fin 1 → Fin d → ℝ := fun _ => v
  have he (a b : Fin 1) : e a ⬝ᵥ e b = if a = b then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim a b)]
    exact hv
  obtain ⟨C, hC, HC⟩ := exists_leftBrownian_volume_remainder_le hd hG β e he p
  refine ⟨C, hC, ?_⟩
  intro t ht X
  have hX (ω : Ω) : (wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ e a)) ^ p = X ω := by
    simp only [X, e, wedgeNorm, det_fin_one, of_apply, euclidNorm]
  have hs : 0 ≤ β ^ 2 * (t : ℝ) := by positivity
  have hcov := hasCov_brownian_smul hG β t
  have hterm (ω : Ω) :
      volumeBilinear e p (Matrix.of.symm (β • G t ω)) (Matrix.of.symm (β • G t ω)) =
        (p / 2) * (((β • G t ω) *ᵥ v) ⬝ᵥ ((β • G t ω) *ᵥ v)) +
        (p * (p - 2) / 2) * (v ⬝ᵥ ((β • G t ω) *ᵥ v)) ^ 2 := by
    rw [volumeBilinear_apply_diag]
    simp only [e, Equiv.apply_symm_apply, Fin.sum_univ_one]
    ring
  have h := HC t ht
  dsimp only at h
  simp_rw [hX, hterm] at h
  have hquad := (integral_length_quadratic_of_isoTensor hd (mul_nonneg hs hS) (mul_nonneg hs hΩ)
    hcov v hv p).2
  rw [hquad, tensorAExp_scale] at h
  convert h using 3
  ring

/-- Small-time generator of the `k`-volume under the right Brownian Euler limit
of covariance `Ĉ`. The bound holds for every real power. -/
theorem exists_integral_wedge_rpow_brownianSL_generator_le
    (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (_hk : 1 ≤ k) (_hkd : k ≤ d) (e : Fin k → Fin d → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let X := fun ω => wedgeNorm (fun a => brownianSL hG t ω *ᵥ e a) ^ p
      Integrable X P ∧
        |(∫ ω, X ω ∂P) - 1 - (t : ℝ) * chatAExpK d k p| ≤ C * (t : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨hGt, hTr⟩ := transpose_brownianSL hd hG
  obtain ⟨C, hC, HC⟩ := exists_leftBrownian_volume_remainder_le hd hGt 1 e he p
  refine ⟨C, hC, ?_⟩
  intro t ht X
  have h := HC t ht
  dsimp only at h
  have hcov : HasCov P (fun ω => (G t ω)ᵀ) (fun i j l m => (t : ℝ) * chat d i j l m) :=
    hGt.cov t
  have hquad := (integral_wedge_quadratic_of_scaled_chat hd hcov e he p).2
  dsimp only at hquad
  have hB (ω : Ω) :=
    volumeBilinear_apply_diag e p (Matrix.of.symm ((G t ω)ᵀ))
  simp only [one_smul] at h
  simp_rw [hB, Equiv.apply_symm_apply, hquad] at h
  have hId := identDistrib_transpose_brownianSL hd hG t
  have hlaw := (hId.symm.trans (IdentDistrib.of_ae_eq hId.aemeasurable_fst (hTr t))).comp
    (measurable_wedgeNorm_rpow_mulVec e p)
  refine ⟨hlaw.integrable_iff.mpr h.1, ?_⟩
  have hEq : (∫ ω, X ω ∂P) =
      ∫ ω, wedgeNorm (fun a => leftBrownian hGt 1 t ω *ᵥ e a) ^ p ∂P := hlaw.integral_eq
  rw [hEq]
  exact h.2

end MatrixChaos.Lengths
