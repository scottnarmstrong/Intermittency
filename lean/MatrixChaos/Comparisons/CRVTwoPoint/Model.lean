module

public import MatrixChaos.Comparisons.CRVTwoPoint.Pair
public import MatrixChaos.Common.Gaussian.Law
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # The two-point function of the exponentials of a Gaussian pair

All pairs `IsCRVPair` with data `(s, k)`, `|k| ≤ s`, have the same law, realized on the fixed
space `crvModel d θ` of two independent matrices with covariance `crvCov θ` by the coupling
`crvCoupling s k`. The normalized two-point function `crvTwoPoint d θ s k` is defined there. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- Two independent centred Gaussian matrices with covariance `crvCov θ`. -/
@[expose] noncomputable def crvModel (d : ℕ) (θ : ℝ) :
    Measure (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
  (Gaussian.gaussianMatrix (crvTensor θ)).prod (Gaussian.gaussianMatrix (crvTensor θ))

/-- The linear map which turns two independent matrices into a pair with data `(s, k)`. -/
@[expose] noncomputable def crvCoupling (s k : ℝ)
    (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
  (√((s + k) / 2) • z.1 + √((s - k) / 2) • z.2, √((s + k) / 2) • z.1 - √((s - k) / 2) • z.2)

/-- The normalized two-point function `F(s, k) = d² E[tr(e^X e^Y)] / (E[tr e^X])²` of a pair
`(X, Y)` with data `(s, k)`; the denominator depends on `s` only and is computed with the pair
with data `(s, s)`. See `IsCRVPair.integral_trace_exp_mul_exp` for arbitrary pairs. -/
@[expose] noncomputable def crvTwoPoint (d : ℕ) (θ s k : ℝ) : ℝ :=
  (∫ z, (NormedSpace.exp (crvCoupling s k z).1 * NormedSpace.exp (crvCoupling s k z).2).trace
      ∂crvModel d θ) /
    ((d : ℝ)⁻¹ * ∫ z, (NormedSpace.exp (crvCoupling s s z).1).trace ∂crvModel d θ) ^ 2

theorem isCovTensor_crvTensor (hd : 2 ≤ d) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    Gaussian.IsCovTensor (crvTensor (d := d) θ) := by
  refine ⟨crvTensor_comm θ, fun M => ?_⟩
  have h2 : (2 : ℝ) ≤ d := mod_cast hd
  have e : ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * crvTensor θ i j k l =
      (1 + θ) / 2 * ∑ i, ∑ j, (M i j * M i j + M i j * M j i) - θ * (∑ i, M i i) ^ 2 := by
    have h (i j k l : Fin d) : M i j * M k l * crvTensor θ i j k l =
        (if i = k then (if j = l then (1 + θ) / 2 * (M i j * M k l) else 0) else 0) +
        (if j = k then (if i = l then (1 + θ) / 2 * (M i j * M k l) else 0) else 0) -
        (if i = j then (if k = l then θ * (M i j * M k l) else 0) else 0) := by
      unfold crvTensor
      split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
    simp only [← Finset.mul_sum, sq, Finset.sum_mul_sum]
    ring
  have h3 : 2 * ∑ i, M i i ^ 2 ≤ ∑ i, ∑ j, (M i j * M i j + M i j * M j i) := by
    have h4 : ∑ i, ∑ j, (M i j * M i j + M i j * M j i) =
        ∑ i, ∑ j, (M i j + M j i) ^ 2 / 2 := by
      have h5 : ∑ i, ∑ j, M j i ^ 2 = ∑ i, ∑ j, M i j ^ 2 := Finset.sum_comm
      have h6 (i j : Fin d) : (M i j + M j i) ^ 2 / 2 =
          (M i j * M i j + M i j * M j i) + (M j i ^ 2 / 2 - M i j ^ 2 / 2) := by ring
      simp only [h6, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, h5]
      ring
    rw [h4, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => (M i j + M j i) ^ 2 / 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
    ring
  have h4 : (∑ i, M i i) ^ 2 ≤ d * ∑ i, M i i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => M i i)
  have h5 : 0 ≤ ∑ i, M i i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : 0 < 1 + θ := by linarith [hθ.1]
  have h7 : θ * (d - 1) ≤ 1 := (le_div_iff₀ (by linarith)).1 hθ.2
  rw [e]
  have h8 := mul_le_mul_of_nonneg_left h3 (half_pos h6).le
  rcases le_total θ 0 with h9 | h9
  · have h10 : θ * (∑ i, M i i) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h9 (sq_nonneg _)
    have h11 := mul_nonneg h6.le h5
    linarith
  · have h10 := mul_le_mul_of_nonneg_left h4 h9
    have h11 := mul_nonneg (sub_nonneg.2 h7) h5
    have h12 : (1 - θ * (d - 1)) * ∑ i, M i i ^ 2 =
      (1 + θ) * ∑ i, M i i ^ 2 - θ * (d * ∑ i, M i i ^ 2) := by ring
    linarith

/-- Two independent copies of a Gaussian vector are jointly Gaussian. -/
private theorem hasGaussianLaw_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {γ : Measure F} (g : HasGaussianLaw id γ) :
    HasGaussianLaw (fun z : F × F => (z.1, z.2)) (γ.prod γ) := by
  have h : IsGaussian γ := by simpa using g.isGaussian_map
  exact IndepFun.hasGaussianLaw
    (HasLaw.hasGaussianLaw (μ := γ) ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩)
    (HasLaw.hasGaussianLaw (μ := γ) ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩)
    (indepFun_prod measurable_id measurable_id)

section Model

variable {θ : ℝ}

private theorem gaussian_facts (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    HasGaussianLaw (E := Fin d → Fin d → ℝ) id (Gaussian.gaussianMatrix (crvTensor (d := d) θ)) ∧
    (∀ i j, MemLp (fun z : Matrix (Fin d) (Fin d) ℝ => z i j) 2
      (Gaussian.gaussianMatrix (crvTensor θ))) ∧
    (∀ i j, ∫ z : Matrix (Fin d) (Fin d) ℝ, z i j ∂Gaussian.gaussianMatrix (crvTensor θ) = 0) ∧
    (∀ i j a b, ∫ z : Matrix (Fin d) (Fin d) ℝ, z i j * z a b
      ∂Gaussian.gaussianMatrix (crvTensor θ) = crvTensor θ i j a b) ∧
    ∀ᵐ z : Matrix (Fin d) (Fin d) ℝ ∂Gaussian.gaussianMatrix (crvTensor θ), zᵀ = z := by
  have hT := isCovTensor_crvTensor hd hθ
  have g : HasGaussianLaw (E := Fin d → Fin d → ℝ) id
      (Gaussian.gaussianMatrix (crvTensor (d := d) θ)) := Gaussian.hasGaussianLaw_gaussianMatrix hT
  have hL (i j : Fin d) : MemLp (fun z : Matrix (Fin d) (Fin d) ℝ => z i j) 2
      (Gaussian.gaussianMatrix (crvTensor θ)) := ((g.eval i).eval j).memLp_two
  have hc := Gaussian.hasCov_gaussianMatrix hT
  have hcov (i j a b : Fin d) : ∫ z : Matrix (Fin d) (Fin d) ℝ, z i j * z a b
      ∂Gaussian.gaussianMatrix (crvTensor θ) = crvTensor θ i j a b :=
    congrFun (congrFun (congrFun (congrFun hc.2 i) j) a) b
  refine ⟨g, hL, fun i j => (hc.1 i j).2, hcov, ?_⟩
  have h (i j : Fin d) : ∀ᵐ z : Matrix (Fin d) (Fin d) ℝ
      ∂Gaussian.gaussianMatrix (crvTensor θ), z j i = z i j := by
    have hi (i j a b : Fin d) : Integrable (fun z : Matrix (Fin d) (Fin d) ℝ => z i j * z a b)
      (Gaussian.gaussianMatrix (crvTensor θ)) := (hL i j).integrable_mul (hL a b)
    have hsq : ∫ z : Matrix (Fin d) (Fin d) ℝ, (z j i - z i j) ^ 2
        ∂Gaussian.gaussianMatrix (crvTensor θ) = 0 := by
      have he : (fun z : Matrix (Fin d) (Fin d) ℝ => (z j i - z i j) ^ 2) = fun z =>
          (z j i * z j i - z j i * z i j) - (z i j * z j i - z i j * z i j) := by
        funext z; ring
      have s1 : Integrable (fun z : Matrix (Fin d) (Fin d) ℝ => z j i * z j i - z j i * z i j)
        (Gaussian.gaussianMatrix (crvTensor θ)) := (hi _ _ _ _).sub (hi _ _ _ _)
      have s2 : Integrable (fun z : Matrix (Fin d) (Fin d) ℝ => z i j * z j i - z i j * z i j)
        (Gaussian.gaussianMatrix (crvTensor θ)) := (hi _ _ _ _).sub (hi _ _ _ _)
      rw [he, integral_sub s1 s2,
        integral_sub (hi _ _ _ _) (hi _ _ _ _), integral_sub (hi _ _ _ _) (hi _ _ _ _),
        hcov, hcov, hcov, hcov, crvTensor_swap_left θ i j, crvTensor_swap_left θ i j,
        crvTensor_swap_right θ i j i j]
      ring
    have h0 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
      ((hL j i).sub (hL i j)).integrable_sq).1 hsq
    filter_upwards [h0] with z hz
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with z hz
  exact Matrix.ext fun i j => hz i j

instance isProbabilityMeasure_crvModel : IsProbabilityMeasure (crvModel d θ) := by
  unfold crvModel; infer_instance

/-- The two matrices of the model are symmetric. -/
theorem ae_symm_crvModel (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∀ᵐ z ∂crvModel d θ, z.1ᵀ = z.1 ∧ z.2ᵀ = z.2 := by
  have h := (gaussian_facts hd hθ).2.2.2.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z h1 h2
  exact ⟨h1, h2⟩

theorem measurable_crvCoupling (s k : ℝ) : Measurable (crvCoupling (d := d) s k) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have h : Continuous (crvCoupling (d := d) s k) := by unfold crvCoupling; fun_prop
  exact h.measurable

/-- The model carries a pair with data `(s, k)` for all `|k| ≤ s`. -/
theorem isCRVPair_crvModel (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    {s k : ℝ} (hk : |k| ≤ s) :
    IsCRVPair (crvModel d θ) (fun z => (crvCoupling s k z).1) (fun z => (crvCoupling s k z).2)
      θ s k := by
  have hsec : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨g, hL, h0, hcov, -⟩ := gaussian_facts hd hθ
  set γ := Gaussian.gaussianMatrix (crvTensor (d := d) θ) with hγ
  have hk' := _root_.abs_le.1 hk
  have hα : √((s + k) / 2) * √((s + k) / 2) = (s + k) / 2 := Real.mul_self_sqrt (by linarith)
  have hβ : √((s - k) / 2) * √((s - k) / 2) = (s - k) / 2 := Real.mul_self_sqrt (by linarith)
  set α := √((s + k) / 2) with hαd
  set β := √((s - k) / 2) with hβd
  have hfst : MeasurePreserving (Prod.fst : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → _)
    (crvModel d θ) γ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → _)
    (crvModel d θ) γ := measurePreserving_snd
  have hL1 (i j : Fin d) : MemLp (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
    z.1 i j) 2 (crvModel d θ) := (hL i j).comp_measurePreserving hfst
  have hL2 (i j : Fin d) : MemLp (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
    z.2 i j) 2 (crvModel d θ) := (hL i j).comp_measurePreserving hsnd
  have m1 {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f) :
      ∫ z, f z.1 ∂crvModel d θ = ∫ x, f x ∂γ := by
    rw [← hfst.map_eq, integral_map measurable_fst.aemeasurable
      hf.measurable.aestronglyMeasurable]
  have m2 {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f) :
      ∫ z, f z.2 ∂crvModel d θ = ∫ x, f x ∂γ := by
    rw [← hsnd.map_eq, integral_map measurable_snd.aemeasurable
      hf.measurable.aestronglyMeasurable]
  have hc (i j : Fin d) : Continuous fun x : Matrix (Fin d) (Fin d) ℝ => x i j :=
    continuous_id.matrix_elem i j
  have h12 (i j a b : Fin d) : ∫ z, z.1 i j * z.2 a b ∂crvModel d θ = 0 := by
    have h := integral_prod_mul (μ := γ) (ν := γ) (fun x => x i j) fun x => x a b
    rw [h0, zero_mul] at h
    exact h
  -- covariances of linear combinations
  have hcomb (p q p' q' : ℝ) (i j a b : Fin d) :
      ∫ z, (p * z.1 i j + q * z.2 i j) * (p' * z.1 a b + q' * z.2 a b) ∂crvModel d θ =
        crvTensor θ i j a b * (p * p' + q * q') := by
    have i1 : Integrable (fun z => p * p' * (z.1 i j * z.1 a b)) (crvModel d θ) :=
      ((hL1 i j).integrable_mul (hL1 a b)).const_mul _
    have i2 : Integrable (fun z => q * q' * (z.2 i j * z.2 a b)) (crvModel d θ) :=
      ((hL2 i j).integrable_mul (hL2 a b)).const_mul _
    have i3 : Integrable (fun z => p * q' * (z.1 i j * z.2 a b)) (crvModel d θ) :=
      ((hL1 i j).integrable_mul (hL2 a b)).const_mul _
    have i4 : Integrable (fun z => q * p' * (z.1 a b * z.2 i j)) (crvModel d θ) :=
      ((hL1 a b).integrable_mul (hL2 i j)).const_mul _
    have e : (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
        (p * z.1 i j + q * z.2 i j) * (p' * z.1 a b + q' * z.2 a b)) = fun z =>
        (p * p' * (z.1 i j * z.1 a b) + q * q' * (z.2 i j * z.2 a b)) +
          (p * q' * (z.1 i j * z.2 a b) + q * p' * (z.1 a b * z.2 i j)) := by
      funext z; ring
    have s1 : Integrable (fun z => p * p' * (z.1 i j * z.1 a b) +
      q * q' * (z.2 i j * z.2 a b)) (crvModel d θ) := i1.add i2
    have s2 : Integrable (fun z => p * q' * (z.1 i j * z.2 a b) +
      q * p' * (z.1 a b * z.2 i j)) (crvModel d θ) := i3.add i4
    rw [e, integral_add s1 s2, integral_add i1 i2, integral_add i3 i4]
    simp only [integral_const_mul, h12]
    rw [m1 (f := fun x => x i j * x a b) ((hc i j).mul (hc a b)),
      m2 (f := fun x => x i j * x a b) ((hc i j).mul (hc a b)), hcov]
    ring
  have hcent (p q : ℝ) (i j : Fin d) :
      ∫ z, (p * z.1 i j + q * z.2 i j) ∂crvModel d θ = 0 := by
    rw [integral_add (((hL1 i j).integrable one_le_two).const_mul _)
      (((hL2 i j).integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul,
      m1 (hc i j), m2 (hc i j), h0, mul_zero, mul_zero, add_zero]
  have e1 (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
      (crvCoupling s k z).1 i j = α * z.1 i j + β * z.2 i j := rfl
  have e2 (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
      (crvCoupling s k z).2 i j = α * z.1 i j + -β * z.2 i j := by
    rw [neg_mul, ← sub_eq_add_neg]; rfl
  refine ⟨?_, ?_, ?_, fun i j => ?_, fun i j => ?_, fun i j a b hij hab => ?_,
    fun i j a b hij hab => ?_, fun i j a b hij hab => ?_⟩
  · have g2 : HasGaussianLaw (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      (z.1, z.2)) (crvModel d θ) := hasGaussianLaw_prod (F := Fin d → Fin d → ℝ) g
    let L₁ : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      ContinuousLinearMap.fst ℝ _ _
    let L₂ : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      ContinuousLinearMap.snd ℝ _ _
    let L : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →L[ℝ]
        Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
      (α • L₁ + β • L₂).prod (α • L₁ - β • L₂)
    exact g2.map_of_measurable L L.continuous.measurable
  · filter_upwards [ae_symm_crvModel hd hθ] with z hz
    simp only [crvCoupling, transpose_add, transpose_smul, hz.1, hz.2]
  · filter_upwards [ae_symm_crvModel hd hθ] with z hz
    simp only [crvCoupling, transpose_sub, transpose_smul, hz.1, hz.2]
  · simp only [e1]; exact hcent _ _ i j
  · simp only [e2]; exact hcent _ _ i j
  · simp only [e1, hcomb]
    rw [hα, hβ, crvCov_eq_crvTensor θ hij hab]; ring
  · simp only [e2, hcomb]
    rw [neg_mul_neg, hα, hβ, crvCov_eq_crvTensor θ hij hab]; ring
  · simp only [e1, e2, hcomb]
    rw [mul_neg, hα, hβ, crvCov_eq_crvTensor θ hij hab]; ring

end Model

/-- The law of a pair is determined by its data. -/
theorem IsCRVPair.identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    {X' Y' : Ω' → Matrix (Fin d) (Fin d) ℝ} {θ s k : ℝ} (h : IsCRVPair P X Y θ s k)
    (h' : IsCRVPair P' X' Y' θ s k) :
    IdentDistrib (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) P P' := by
  have hsec : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have := h.gaussian.isProbabilityMeasure
  have := h'.gaussian.isProbabilityMeasure
  let L : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →L[ℝ]
      (Bool → Matrix (Fin d) (Fin d) ℝ) :=
    ContinuousLinearMap.pi fun b => bif b then ContinuousLinearMap.fst ℝ _ _
      else ContinuousLinearMap.snd ℝ _ _
  have hLm : Measurable L := by
    refine Measurable.of_eval fun b => ?_
    cases b
    · exact measurable_snd
    · exact measurable_fst
  have hL (M N : Matrix (Fin d) (Fin d) ℝ) (b : Bool) : L (M, N) b = bif b then M else N := by
    cases b <;> rfl
  have g := h.gaussian.map_of_measurable L hLm
  have g' := h'.gaussian.map_of_measurable L hLm
  have hid := Gaussian.identDistrib_pi_of_cov (X := fun b ω => L (X ω, Y ω) b)
    (Y := fun b ω => L (X' ω, Y' ω) b) g g'
    (fun b i j => by
      cases b
      · exact h.centred_right i j
      · exact h.centred_left i j)
    (fun b i j => by
      cases b
      · exact h'.centred_right i j
      · exact h'.centred_left i j)
    (fun b c i j a a' => by
      cases b <;> cases c <;> simp only [hL, Bool.cond_true, Bool.cond_false]
      · rw [h.swap.integral_left_mul_left, h'.swap.integral_left_mul_left]
      · rw [h.swap.integral_left_mul_right, h'.swap.integral_left_mul_right]
      · rw [h.integral_left_mul_right, h'.integral_left_mul_right]
      · rw [h.integral_left_mul_left, h'.integral_left_mul_left])
  exact hid.comp (u := fun f : Bool → Matrix (Fin d) (Fin d) ℝ => (f true, f false))
    ((measurable_pi_apply true).prodMk (measurable_pi_apply false))

end MatrixChaos.Comparisons
