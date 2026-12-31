module

public import MatrixChaos.Triadic.Mart.Mean
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! # Gaussian coupling for pairs of triadic field values -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The magnitude of a positive definite kernel is bounded by its value at zero. -/
theorem abs_kernel_le_at_zero (hk : IsPosDefKernel k₀) (z : EuclideanSpace ℝ (Fin d)) :
    |k₀ z| ≤ k₀ 0 := by
  let pts : Fin 2 → EuclideanSpace ℝ (Fin d) := ![z, 0]
  have hp := hk 2 pts
  have he : k₀ (-z) = k₀ z := by
    have hh := congrFun (congrFun hp.1.eq (0 : Fin 2)) (1 : Fin 2)
    change k₀ (pts 1 - pts 0) = k₀ (pts 0 - pts 1) at hh
    simpa [pts] using hh
  have hσ (u : ℝ) : 0 ≤ k₀ 0 + u * k₀ z + u * (k₀ z + u * k₀ 0) := by
    have hh := hp.dotProduct_mulVec_nonneg (![1, u] : Fin 2 → ℝ)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, sub_self, sub_zero,
      zero_sub, pts, he] at hh
    simpa only [mul_one, mul_comm (k₀ z) u, mul_comm (k₀ 0) u] using hh
  exact abs_le.2 ⟨by linarith only [hσ 1], by linarith only [hσ (-1)]⟩

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private def pairFamily (p : Mat d × Mat d) : Bool → Mat d :=
  fun i => if i then p.2 else p.1

private def pairFamilyCLM : (Mat d × Mat d) →L[ℝ] (Bool → Mat d) :=
  ContinuousLinearMap.pi fun i => if i then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _

private theorem pairFamilyCLM_apply (p : Mat d × Mat d) : pairFamilyCLM p = pairFamily p := by
  funext i
  cases i <;> rfl

/-- Two centred Gaussian matrix pairs with the same entrywise second moments have the same law. -/
theorem identDistrib_gaussian_pair
    {U : Ω → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ}
    {V : Ω' → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ}
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P')
    (hU₁ : ∀ a b, ∫ ω, (U ω).1 a b ∂P = 0) (hU₂ : ∀ a b, ∫ ω, (U ω).2 a b ∂P = 0)
    (hV₁ : ∀ a b, ∫ ω, (V ω).1 a b ∂P' = 0) (hV₂ : ∀ a b, ∫ ω, (V ω).2 a b ∂P' = 0)
    (h₁ : ∀ a b c e, ∫ ω, (U ω).1 a b * (U ω).1 c e ∂P = ∫ ω, (V ω).1 a b * (V ω).1 c e ∂P')
    (h₂ : ∀ a b c e, ∫ ω, (U ω).2 a b * (U ω).2 c e ∂P = ∫ ω, (V ω).2 a b * (V ω).2 c e ∂P')
    (h₁₂ : ∀ a b c e, ∫ ω, (U ω).1 a b * (U ω).2 c e ∂P = ∫ ω, (V ω).1 a b * (V ω).2 c e ∂P') :
    IdentDistrib U V P P' := by
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hgU : HasGaussianLaw (pairFamily ∘ U) P := by
    simpa only [Function.comp_def, pairFamilyCLM_apply] using
      hU.map_of_measurable pairFamilyCLM pairFamilyCLM.continuous.measurable
  have hgV : HasGaussianLaw (pairFamily ∘ V) P' := by
    simpa only [Function.comp_def, pairFamilyCLM_apply] using
      hV.map_of_measurable pairFamilyCLM pairFamilyCLM.continuous.measurable
  have h := Gaussian.identDistrib_pi_of_cov (X := fun i ω => pairFamily (U ω) i)
    (Y := fun i ω => pairFamily (V ω) i) hgU hgV
    (fun i a b => by cases i; exacts [hU₁ a b, hU₂ a b])
    (fun i a b => by cases i; exacts [hV₁ a b, hV₂ a b]) ?_
  · simpa only [Function.comp_def, pairFamily, Bool.false_eq_true, ite_false, ite_true, Prod.eta] using
      h.comp ((measurable_pi_apply false).prodMk (measurable_pi_apply true))
  · intro i j a b c e
    cases i <;> cases j
    · exact h₁ a b c e
    · exact h₁₂ a b c e
    · simpa only [pairFamily, Bool.false_eq_true, ite_false, ite_true, mul_comm] using h₁₂ c e a b
    · exact h₂ a b c e

/-- A coupling with correlation ρ, formed from two independent copies on the product space. -/
@[expose] noncomputable def gaussianCorrelationPair (G : Ω → Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (p : Ω × Ω) : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
  (G p.1, ρ • G p.1 + Real.sqrt (1 - ρ ^ 2) • G p.2)

private def correlationCLM (ρ s : ℝ) : (Mat d × Mat d) →L[ℝ] (Mat d × Mat d) :=
  let f := ContinuousLinearMap.fst ℝ (Mat d) (Mat d)
  let g := ContinuousLinearMap.snd ℝ (Mat d) (Mat d)
  f.prod (ρ • f + s • g)

private theorem correlationCLM_apply (ρ s : ℝ) (p : Mat d × Mat d) :
    correlationCLM ρ s p = (p.1, ρ • p.1 + s • p.2) := rfl

/-- The coupling is jointly Gaussian. -/
theorem hasGaussianLaw_gaussianCorrelationPair {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hG : HasGaussianLaw G P) (hm : Measurable G) (ρ : ℝ) :
    HasGaussianLaw (gaussianCorrelationPair G ρ) (P.prod P) := by
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hprod : HasGaussianLaw (Prod.map G G) (P.prod P) := by
    refine ⟨(hm.prodMap hm).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map P P hm hm]
    let mG : Measure (Fin d → Fin d → ℝ) := P.map G
    have hh : HasGaussianLaw (E := Fin d → Fin d → ℝ) G P := hG
    let _ : IsGaussian mG := hh.isGaussian_map
    exact (inferInstance : IsGaussian (mG.prod mG))
  change HasGaussianLaw (fun p : Ω × Ω => (G p.1, ρ • G p.1 + Real.sqrt (1 - ρ ^ 2) • G p.2)) (P.prod P)
  simpa only [Function.comp_def, correlationCLM_apply, Prod.map_fst, Prod.map_snd] using
    hprod.map_of_measurable (correlationCLM ρ (Real.sqrt (1 - ρ ^ 2)))
      ((correlationCLM ρ _).continuous.measurable)

private theorem gaussianCorrelationPair_moments {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    {T : Fin d → Fin d → Fin d → Fin d → ℝ} (hG : HasCov P G T) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (∀ a b, ∫ p, (gaussianCorrelationPair G ρ p).1 a b ∂P.prod P = 0) ∧
    (∀ a b, ∫ p, (gaussianCorrelationPair G ρ p).2 a b ∂P.prod P = 0) ∧
    (∀ a b c e, ∫ p, (gaussianCorrelationPair G ρ p).1 a b *
      (gaussianCorrelationPair G ρ p).1 c e ∂P.prod P = T a b c e) ∧
    (∀ a b c e, ∫ p, (gaussianCorrelationPair G ρ p).2 a b *
      (gaussianCorrelationPair G ρ p).2 c e ∂P.prod P = T a b c e) ∧
    (∀ a b c e, ∫ p, (gaussianCorrelationPair G ρ p).1 a b *
      (gaussianCorrelationPair G ρ p).2 c e ∂P.prod P = T a b c e * ρ) := by
  let s := Real.sqrt (1 - ρ ^ 2)
  have hs : s ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (by simpa only [one_pow] using (sq_le_sq (a := ρ) (b := 1)).2 (by simpa using hρ)))
  let A (a b : Fin d) (p : Ω × Ω) := G p.1 a b
  let B (a b : Fin d) (p : Ω × Ω) := G p.2 a b
  have hA a b : MemLp (A a b) 2 (P.prod P) := (hG.1 a b).1.comp_measurePreserving measurePreserving_fst
  have hB a b : MemLp (B a b) 2 (P.prod P) := (hG.1 a b).1.comp_measurePreserving measurePreserving_snd
  have hAA a b c e : ∫ p, A a b p * A c e p ∂P.prod P = T a b c e := by
    have h := congrFun (congrFun (congrFun (congrFun hG.2 a) b) c) e
    change (∫ p, (fun ω => G ω a b * G ω c e) p.1 ∂P.prod P) = _
    rw [integral_fun_fst (μ := P) (ν := P) (fun ω => G ω a b * G ω c e),
      probReal_univ, one_smul]
    exact h
  have hBB a b c e : ∫ p, B a b p * B c e p ∂P.prod P = T a b c e := by
    have h := congrFun (congrFun (congrFun (congrFun hG.2 a) b) c) e
    change (∫ p, (fun ω => G ω a b * G ω c e) p.2 ∂P.prod P) = _
    rw [integral_fun_snd (μ := P) (ν := P) (fun ω => G ω a b * G ω c e),
      probReal_univ, one_smul]
    exact h
  have hAB a b c e : ∫ p, A a b p * B c e p ∂P.prod P = 0 := by
    rw [integral_prod_mul (fun ω => G ω a b) (fun ω => G ω c e), (hG.1 a b).2, zero_mul]
  have hBA a b c e : ∫ p, B a b p * A c e p ∂P.prod P = 0 := by
    simpa only [mul_comm] using hAB c e a b
  have ha a b : ∫ p, A a b p ∂P.prod P = 0 := by
    change (∫ p, (fun ω => G ω a b) p.1 ∂P.prod P) = _
    rw [integral_fun_fst (μ := P) (ν := P) (fun ω => G ω a b),
      probReal_univ, one_smul, (hG.1 a b).2]
  have hb a b : ∫ p, B a b p ∂P.prod P = 0 := by
    change (∫ p, (fun ω => G ω a b) p.2 ∂P.prod P) = _
    rw [integral_fun_snd (μ := P) (ν := P) (fun ω => G ω a b),
      probReal_univ, one_smul, (hG.1 a b).2]
  refine ⟨ha, ?_, hAA, ?_, ?_⟩
  · intro a b
    change (∫ p, ρ * A a b p + s * B a b p ∂P.prod P) = _
    rw [integral_add (((hA a b).integrable one_le_two).const_mul ρ)
      (((hB a b).integrable one_le_two).const_mul s), integral_const_mul, integral_const_mul,
      ha, hb, mul_zero, mul_zero, add_zero]
  · intro a b c e
    change (∫ p, (ρ * A a b p + s * B a b p) * (ρ * A c e p + s * B c e p) ∂P.prod P) = _
    simp_rw [show ∀ p, (ρ * A a b p + s * B a b p) * (ρ * A c e p + s * B c e p) =
      (ρ ^ 2 * (A a b p * A c e p) + (ρ * s) * (A a b p * B c e p)) +
      ((s * ρ) * (B a b p * A c e p) + s ^ 2 * (B a b p * B c e p)) from fun p => by ring]
    have h₁ : Integrable (fun p => A a b p * A c e p) (P.prod P) := (hA a b).integrable_mul (hA c e)
    have h₂ : Integrable (fun p => A a b p * B c e p) (P.prod P) := (hA a b).integrable_mul (hB c e)
    have h₃ : Integrable (fun p => B a b p * A c e p) (P.prod P) := (hB a b).integrable_mul (hA c e)
    have h₄ : Integrable (fun p => B a b p * B c e p) (P.prod P) := (hB a b).integrable_mul (hB c e)
    have hadd := integral_add ((h₁.const_mul (ρ ^ 2)).add (h₂.const_mul (ρ * s)))
      ((h₃.const_mul (s * ρ)).add (h₄.const_mul (s ^ 2)))
    simp only [Pi.add_apply] at hadd
    rw [hadd, integral_add (h₁.const_mul _) (h₂.const_mul _), integral_add (h₃.const_mul _) (h₄.const_mul _)]
    simp only [integral_const_mul, hAA, hAB, hBA, hBB, hs, mul_zero, add_zero, zero_add]
    ring
  · intro a b c e
    change (∫ p, A a b p * (ρ * A c e p + s * B c e p) ∂P.prod P) = _
    simp_rw [show ∀ p, A a b p * (ρ * A c e p + s * B c e p) =
      ρ * (A a b p * A c e p) + s * (A a b p * B c e p) from fun p => by ring]
    have h₁ : Integrable (fun p => A a b p * A c e p) (P.prod P) := (hA a b).integrable_mul (hA c e)
    have h₂ : Integrable (fun p => A a b p * B c e p) (P.prod P) := (hA a b).integrable_mul (hB c e)
    rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul,
      hAA, hAB, mul_zero, add_zero, mul_comm]

/-- The second marginal of the coupling has the original Gaussian law. -/
theorem identDistrib_gaussianCorrelationPair_snd {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    {T : Fin d → Fin d → Fin d → Fin d → ℝ} (hG : HasGaussianLaw G P)
    (hcov : HasCov P G T) (hm : Measurable G) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IdentDistrib (fun p => (gaussianCorrelationPair G ρ p).2) G (P.prod P) P := by
  obtain ⟨_, hc, _, hv, _⟩ := gaussianCorrelationPair_moments hcov hρ
  have hp := hasGaussianLaw_gaussianCorrelationPair hG hm ρ
  have hs : HasGaussianLaw (E := Fin d → Fin d → ℝ)
      (fun p => (gaussianCorrelationPair G ρ p).2) (P.prod P) :=
    hp.map_of_measurable (ContinuousLinearMap.snd ℝ _ _) measurable_snd
  refine Gaussian.identDistrib_of_hasCov hs hG ⟨fun i j => ⟨?_, hc i j⟩, ?_⟩ hcov
  · exact (hs.map_of_measurable (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i)
      ((measurable_pi_apply j).comp (measurable_pi_apply i))).memLp_two
  · funext i j a b
    exact hv i j a b

/-- Invariance under simultaneous orthogonal conjugation passes to the coupling. -/
theorem identDistrib_gaussianCorrelationPair_conj {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hm : Measurable G) (ρ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (h : IdentDistrib (fun ω => R * G ω * Rᵀ) G P P) :
    IdentDistrib (fun p => (R * (gaussianCorrelationPair G ρ p).1 * Rᵀ,
      R * (gaussianCorrelationPair G ρ p).2 * Rᵀ)) (gaussianCorrelationPair G ρ) (P.prod P) (P.prod P) := by
  let L := orthogonalConj R
  let V := fun ω => R * G ω * Rᵀ
  have hmV : Measurable V := L.continuous.measurable.comp hm
  have hi : IdentDistrib (Prod.map V V) (Prod.map G G) (P.prod P) (P.prod P) :=
    ⟨(hmV.prodMap hmV).aemeasurable, (hm.prodMap hm).aemeasurable,
      by rw [← Measure.map_prod_map P P hmV hmV, ← Measure.map_prod_map P P hm hm, h.map_eq]⟩
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hs := hi.comp (correlationCLM ρ (Real.sqrt (1 - ρ ^ 2))).continuous.measurable
  have he (v w : Ω) :
      ρ • V v + Real.sqrt (1 - ρ ^ 2) • V w = L (ρ • G v + Real.sqrt (1 - ρ ^ 2) • G w) := by
    rw [map_add, map_smul, map_smul]
    rfl
  change IdentDistrib (fun p => (V p.1, L (ρ • G p.1 + Real.sqrt (1 - ρ ^ 2) • G p.2)))
    (fun p => (G p.1, ρ • G p.1 + Real.sqrt (1 - ρ ^ 2) • G p.2)) (P.prod P) (P.prod P)
  simpa only [Function.comp_def, correlationCLM_apply, Prod.map_fst, Prod.map_snd, he] using hs

/-- The law of two triadic field values is realized by the Gaussian correlation coupling. -/
theorem identDistrib_triadicNoise_pair (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hm : Measurable (fun ω => X 0 ω 0)) (hk : SatisfiesK1 k₀)
    (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω => (X k ω x, X k ω y))
      (gaussianCorrelationPair (fun ω => X 0 ω 0) (k₀ ((3 : ℝ) ^ k • (x - y)) / k₀ 0))
      P (P.prod P) := by
  have hgauss (z : EuclideanSpace ℝ (Fin d)) :
      HasGaussianLaw (E := Fin d → Fin d → ℝ) (fun ω => X 0 ω z) P :=
    hasGaussianLaw_triadicNoise_eval hX 0 z
  let ρ := k₀ ((3 : ℝ) ^ k • (x - y)) / k₀ 0
  have hκ : 0 < k₀ 0 := hk.2.2.2.1
  have hρ : |ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hκ, div_le_one hκ]
    exact abs_kernel_le_at_zero hk.2.2.1 _
  have hcov := hasCov_triadicNoise_eval hX 0 0
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun z ω => X k ω z) P := hX.gaussian k
  obtain ⟨h₁, h₂, h₁₁, h₂₂, h₁₂⟩ := gaussianCorrelationPair_moments hcov hρ
  refine identDistrib_gaussian_pair (hg.hasGaussianLaw_prodMk (s := x) (t := y))
    (hasGaussianLaw_gaussianCorrelationPair (hgauss 0) hm ρ) (hX.centred k x) (hX.centred k y)
    h₁ h₂ (fun a b c e => ?_) (fun a b c e => ?_) (fun a b c e => ?_)
  · rw [h₁₁]
    simpa only [isoTensor_scale, sub_self, smul_zero] using hX.cov k x x a b c e
  · rw [h₂₂]
    simpa only [isoTensor_scale, sub_self, smul_zero] using hX.cov k y y a b c e
  · rw [h₁₂, hX.cov]
    simp only [isoTensor_scale, ρ]
    rw [mul_assoc, mul_div_cancel₀ _ hκ.ne']

end MatrixChaos.Triadic
