module

public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.matrixIntegral
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Kernel.K2
import MatrixChaos.Lengths.Gram.Basic
import MatrixChaos.Noise.Moments2.Products

/-! # The mean of the energy density, spatially averaged

`sections/10-pf-noise.tex:54–55`: `E[∫_A tr(Φᵗ Φ 𝓟_s) dx] = ∫_A |Φ|² dx`, since `E[𝓟_s(x)] = Id`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
theorem integral_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → Ω → ℝ)
    (hf : ∀ i j, Integrable (f i j) P) :
    ∫ ω, ∑ i ∈ s, ∑ j ∈ t, f i j ω ∂P = ∑ i ∈ s, ∑ j ∈ t, ∫ ω, f i j ω ∂P := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j

omit [IsProbabilityMeasure P] in
theorem integral_frob_right {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, Integrable (fun ω => M ω i j) P) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, frob A (M ω) ∂P = frob A (matrixIntegral P M) := by
  simp only [frob_eq_sum_entries, matrixIntegral, Matrix.of_apply]
  refine (integral_sum_sum Finset.univ Finset.univ (fun i j ω => A i j * M ω i j)
    fun i j => (hM i j).const_mul _).trans ?_
  simp only [integral_const_mul]

/-- `E[𝓟_s(x)] = Id`. -/
theorem matrixIntegral_energyDensity (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    matrixIntegral P (fun ω => energyDensity (1 / 2) (1 / 2) β E' s ω x) = 1 := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  obtain ⟨hG, hB⟩ := sepChaos_eq_leftBrownian hd (by norm_num) (by norm_num) (by simp) hk1 hk0 hX β x
  have hmean := Lengths.matrixIntegral_transpose_mul_leftBrownian hd (by norm_num) (by norm_num)
    (by simp) hG β s
  have hpoint : (fun ω => E' s ω x) =ᵐ[P] leftBrownian hG β s := by
    rw [← hB s]; exact hE'.2 s x
  ext i j
  have h1 : (fun ω => energyDensity (1 / 2) (1 / 2) β E' s ω x i j) =ᵐ[P] fun ω =>
      Real.exp (-(tensorC (1 / 2) (1 / 2) * β ^ 2 * s)) *
        ((leftBrownian hG β s ω)ᵀ * leftBrownian hG β s ω) i j := by
    filter_upwards [hpoint] with ω hω
    simp only [energyDensity, hω, Matrix.smul_apply, smul_eq_mul]
  simp only [matrixIntegral, Matrix.of_apply]
  rw [integral_congr_ae h1, integral_const_mul]
  have := congrFun (congrFun hmean i) j
  simp only [matrixIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]


/-- The entries of `Φᵗ Φ 𝓟_s` are integrable on `P ⊗ (volume restricted to a bounded set)`. -/
theorem integrable_prod_gram_energyDensity (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, frobNorm (Φ x) ≤ F)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAb : Bornology.IsBounded A) (s : ℝ≥0) (i j : Fin d) :
    Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      ((Φ p.2)ᵀ * Φ p.2) i j * energyDensity (1 / 2) (1 / 2) β E' s p.1 p.2 i j)
      (P.prod (volume.restrict A)) := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hAb.measure_lt_top (μ := volume)⟩
  let K : ℝ := F ^ 2 + 1
  have hK : 0 < K := by positivity
  have hent (x : EuclideanSpace ℝ (Fin d)) : |((Φ x)ᵀ * Φ x) i j| ≤ F ^ 2 := by
    have := abs_apply_le_frobNorm ((Φ x)ᵀ * Φ x) i j
    refine this.trans ?_
    have h0 := frobNorm_nonneg (Φ x)
    have : frobNorm ((Φ x)ᵀ * Φ x) ≤ frobNorm (Φ x) ^ 2 := by
      refine (frobNorm_mul_le _ _).trans_eq ?_
      rw [noise_frobNorm_transpose, sq]
    exact this.trans (pow_le_pow_left₀ h0 (hΦb x) 2)
  have hfm : Measurable fun x => ((Φ x)ᵀ * Φ x) i j / K := by
    simp only [Matrix.mul_apply, transpose_apply]
    exact (Finset.measurable_fun_sum _ fun k _ => (hΦm.eval.eval).mul (hΦm.eval.eval)).div_const _
  have hfb : ∀ x, |((Φ x)ᵀ * Φ x) i j / K| ≤ 1 := fun x => by
    rw [abs_div, abs_of_pos hK, div_le_one hK]
    exact (hent x).trans (by simp [K])
  have h := (Energy.memLp_weighted_energyDensity (P := P) (β := β) hd (by norm_num) (by norm_num)
    (by simp) hk1 hk0 hE' s (μ := volume.restrict A) hfm hfb i j (q := 1) le_rfl).integrable
    (by simp)
  refine (h.const_mul K).congr (.of_forall fun p => ?_)
  field_simp

/-- `E ∫_A tr(Φᵗ Φ 𝓟_s) dx = ∫_A |Φ|² dx`, and the integrand is integrable. -/
theorem integral_integral_frob_energyDensity (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, frobNorm (Φ x) ≤ F)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAb : Bornology.IsBounded A) (s : ℝ≥0) :
    Integrable (fun ω => ∫ x in A, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x))
        P ∧
      ∫ ω, (∫ x in A, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x)) ∂P =
        ∫ x in A, frobNorm (Φ x) ^ 2 := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hAb.measure_lt_top (μ := volume)⟩
  let μ := volume.restrict A
  let G (p : Ω × EuclideanSpace ℝ (Fin d)) :=
    frob ((Φ p.2)ᵀ * Φ p.2) (energyDensity (1 / 2) (1 / 2) β E' s p.1 p.2)
  have hint := integrable_prod_gram_energyDensity hX hd hk hE' hΦm hΦb hAb s
  have hGi : Integrable G (P.prod μ) := by
    simp only [G, frob_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  have hmean (x : EuclideanSpace ℝ (Fin d)) :
      ∫ ω, G (ω, x) ∂P = frobNorm (Φ x) ^ 2 := by
    have hi (i j : Fin d) : Integrable (fun ω => energyDensity (1 / 2) (1 / 2) β E' s ω x i j) P := by
      have := (Energy.integral_abs_energyDensity_rpow_le (P := P) (β := β) hd (by norm_num)
        (by norm_num) (by simp) hk1 hk0 hE' s x i j (q := 1) le_rfl).1
      have hm := (Energy.measurable_energyDensity_apply hE' s i j).comp
        (measurable_id.prodMk (measurable_const (a := x)))
      refine (integrable_norm_iff hm.aestronglyMeasurable).1 ?_
      simpa only [Real.rpow_one, Real.norm_eq_abs, Function.comp_apply, id_eq] using this
    have hE := matrixIntegral_energyDensity hX hd hk hE' s x
    simp only [G]
    rw [integral_frob_right hi, hE]
    rw [frobNorm_sq_eq_sum_entries]
    simp only [frob, transpose_mul, transpose_transpose, mul_one, Matrix.trace, diag_apply,
      Matrix.mul_apply, transpose_apply, sq]
    exact Finset.sum_comm
  refine ⟨hGi.integral_prod_left, ?_⟩
  change ∫ ω, (∫ x, G (ω, x) ∂μ) ∂P = _
  rw [integral_integral_swap hGi]
  exact integral_congr_ae (.of_forall hmean)

end MatrixChaos.Noise
