module

public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.IsSepNoise
import MatrixChaos.Common.Gaussian.Law
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Instances.Matrix

/-! # The [CRV13] fields from the separable noise with symmetric values

For `σ_Ω² = 0` and `σ_S² = g_* (d + 2) / 2` the noise of Definition 4.2 has symmetric values
almost surely, and (a jointly measurable version of) its value at time `t`, symmetrized, is a
field as in `IsCRVField` with `θ = 1/(d - 1)` and `K_ε = g_* K_t(·, 0)`
(`sections/01-statements.tex:527`). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The isotropic tensor with `σ_Ω² = 0` is the covariance pattern of [CRV13] on the entries on
and above the diagonal. -/
private theorem crv_isoTensor_eq (hd : 2 ≤ d) (gstar : ℝ) {i j k l : Fin d} (hij : i ≤ j)
    (hkl : k ≤ l) :
    isoTensor d (gstar * (d + 2) / 2) 0 i j k l =
      gstar * crvCov (1 / ((d : ℝ) - 1)) i j k l := by
  have h2 : (2 : ℝ) ≤ d := mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) + 2 ≠ 0 := by linarith
  have h4 : (d : ℝ) ≠ 0 := by linarith
  have hS : lambdaS d (gstar * (d + 2) / 2) = gstar * d / (d - 1) := by
    unfold lambdaS
    field_simp
  have hΩ : lambdaOmega d 0 = 0 := by simp [lambdaOmega]
  unfold isoTensor crvCov
  rw [hS, hΩ]
  by_cases hdiag : i = j ∧ k = l
  · obtain ⟨rfl, rfl⟩ := hdiag
    by_cases hik : i = k
    · simp only [hik, and_self, ite_true]
      field_simp
      ring
    · simp only [hik, and_self, ite_true, ite_false]
      field_simp
      ring
  have htr : (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) = 0 := by
    by_cases h : i = j
    · rw [ite_eq_right fun h' => hdiag ⟨h, h'⟩, mul_zero]
    · rw [ite_eq_right h, zero_mul]
  have hswap : ¬(i = l ∧ j = k) := by
    rintro ⟨rfl, rfl⟩
    exact hdiag ⟨le_antisymm hij hkl, le_antisymm hkl hij⟩
  have hsw : (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) = 0 := by
    by_cases h : i = l
    · rw [ite_eq_right fun h' => hswap ⟨h, h'⟩, mul_zero]
    · rw [ite_eq_right h, zero_mul]
  rw [ite_eq_right hdiag, mul_assoc _ (if i = l then (1 : ℝ) else 0), hsw,
    mul_assoc _ (if i = j then (1 : ℝ) else 0), htr]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    field_simp
    ring
  · have hd' : (if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) = 0 := by
      by_cases h' : i = k
      · rw [ite_eq_right fun h'' => h ⟨h', h''⟩, mul_zero]
      · rw [ite_eq_right h', zero_mul]
    rw [ite_eq_right h, mul_assoc _ (if i = k then (1 : ℝ) else 0), hd']
    ring

/-- A centred Gaussian noise with `σ_Ω² = 0` is almost surely symmetric. -/
private theorem crv_ae_symm {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsSepNoise P X σS2 0 k₀) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P, (X t ω x)ᵀ = X t ω x := by
  have := hX.gaussian.isProbabilityMeasure
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  have hm (i j : Fin d) : MemLp (fun ω => X t ω x i j) 2 P :=
    (((g.hasGaussianLaw_eval (t, x)).eval i).eval j).memLp_two
  have h (i j : Fin d) : ∀ᵐ ω ∂P, X t ω x j i = X t ω x i j := by
    have hmul (a b c e : Fin d) : Integrable (fun ω => X t ω x a b * X t ω x c e) P :=
      (hm a b).integrable_mul (hm c e)
    have hsq : ∫ ω, (X t ω x j i - X t ω x i j) ^ 2 ∂P = 0 := by
      have he : (fun ω => (X t ω x j i - X t ω x i j) ^ 2) = fun ω =>
          (X t ω x j i * X t ω x j i - X t ω x j i * X t ω x i j) -
            (X t ω x i j * X t ω x j i - X t ω x i j * X t ω x i j) := by
        funext ω
        ring
      rw [he, integral_sub, integral_sub (hmul _ _ _ _) (hmul _ _ _ _),
        integral_sub (hmul _ _ _ _) (hmul _ _ _ _), hX.cov, hX.cov, hX.cov, hX.cov]
      · have hΩ : lambdaOmega d 0 = 0 := by simp [lambdaOmega]
        simp only [isoTensor, hΩ, eq_comm (a := j) (b := i), ite_true]
        ring
      · exact (hmul _ _ _ _).sub (hmul _ _ _ _)
      · exact (hmul _ _ _ _).sub (hmul _ _ _ _)
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
      ((hm j i).sub (hm i j)).integrable_sq).1 hsq
    filter_upwards [h0] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with ω hω
  exact Matrix.ext fun i j => hω i j

/-- The symmetrized value at time `t` of a jointly measurable version of the symmetric noise is a
field of [CRV13] with `θ = 1/(d - 1)` and the cut-off kernel `g_* K_t(·, 0)`. -/
theorem exists_isCRVField_kernelK (hd : 2 ≤ d)
    {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {gstar : ℝ}
    {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsSepNoise P X (gstar * (d + 2) / 2) 0 k₀)
    (hX' : Measurable fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => X' p.2.1 p.1 p.2.2)
    (hXX' : ∀ x, ∀ᵐ ω ∂P, ∀ t, X' t ω x = X t ω x) (t : ℝ≥0) :
    ∃ Y : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsCRVField P Y (1 / ((d : ℝ) - 1)) (fun z => gstar * kernelK k₀ t z 0) := by
  have := hX.gaussian.isProbabilityMeasure
  let S (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (2⁻¹ : ℝ) • (A + Aᵀ)
  have hS : Continuous S :=
    Continuous.const_smul (continuous_id.add continuous_id.matrix_transpose) (2⁻¹ : ℝ)
  let Y (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := S (X' t ω x)
  have hY (x : EuclideanSpace ℝ (Fin d)) : (fun ω => Y ω x) =ᵐ[P] fun ω => X t ω x := by
    filter_upwards [hXX' x, crv_ae_symm hX t x] with ω h1 h2
    simp only [Y, S, h1 t, h2, ← two_smul ℝ (X t ω x), smul_smul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul]
  have hYm : Measurable (Function.uncurry Y) := by
    have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
    have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    exact hS.measurable.comp (hX'.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have gX : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun x : EuclideanSpace ℝ (Fin d) => fun ω => Y ω x) P :=
    (gX.comp_right fun x => (t, x)).congr fun x => (hY x).symm
  have hmean (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : ∫ ω, Y ω x i j ∂P = 0 := by
    rw [← hX.centred t x i j]
    exact integral_congr_ae ((hY x).fun_comp fun A => A i j)
  have hcov (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
      ∫ ω, Y ω x i j * Y ω y k l ∂P =
        isoTensor d (gstar * (d + 2) / 2) 0 i j k l * kernelK k₀ t (x - y) 0 := by
    have hk : kernelK k₀ t (x - y) 0 = kernelK k₀ t x y := by simp [kernelK]
    rw [hk, ← min_self t, ← hX.cov]
    refine integral_congr_ae ?_
    filter_upwards [hY x, hY y] with ω h1 h2
    rw [h1, h2]
  refine ⟨Y, ⟨hYm, g, hmean, fun z => ?_, fun ω x => ?_, fun x y i j k l hij hkl => ?_⟩⟩
  · refine (identDistrib_iff_forall_finset_identDistrib
      (Measurable.of_eval fun x => (hYm.comp measurable_prodMk_right :
        Measurable fun ω => Y ω (x + z))).aemeasurable
      (Measurable.of_eval fun x => (hYm.comp measurable_prodMk_right :
        Measurable fun ω => Y ω x)).aemeasurable).2 fun I => ?_
    refine Gaussian.identDistrib_pi_of_cov (X := fun (i : I) ω => Y ω (i.1 + z))
      (Y := fun (i : I) ω => Y ω i.1) ((g.comp_right fun x => x + z).hasGaussianLaw I)
      (g.hasGaussianLaw I) (fun _ => hmean _) (fun _ => hmean _) fun i j a b a' b' => ?_
    rw [hcov, hcov, add_sub_add_right_eq_sub]
  · simp only [Y, S, transpose_smul, transpose_add, transpose_transpose, add_comm]
  · rw [hcov, crv_isoTensor_eq hd gstar hij hkl]
    ring

end MatrixChaos.Comparisons
