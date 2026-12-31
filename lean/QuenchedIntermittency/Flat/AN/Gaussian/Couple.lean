module

public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Flat.AN.Gaussian.Sum
public import Mathlib.MeasureTheory.Measure.Support
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Flat.Analytic.Real.Line
import QuenchedIntermittency.Gauss.Null.Null
import Mathlib.Probability.Independence.Basic

/-! # Zeros of an analytic function on `G + R`, `G` Gaussian, `R` independent with symmetric support

Let `α_n` be probability measures on `𝓑` with centred Gaussian functionals and `β_n` such that
`β_n`-almost every `y` lies in the support of `α_n`.  Then for the sums `G = Σ a_n ∼ ⊗ α_n` and
`R = Σ b_n ∼ ⊗ β_n`, independent, `ℙ[f(G + R) = 0] = 0` for every real-analytic `f` with `f(0) ≠ 0`
(`qianG_prod_null`): the law of `G` is a centred Gaussian measure, `-R` lies a.s. in its support
(`ℓ`-symmetry of centred Gaussian measures, products and sums of points of supports), and for
each such `R`, `b ↦ f(R + b)` is continuous, analytic along lines and nonzero at `-R`
(Lemma 9.4, then Fubini).
Source: *Quenched intermittency*, `sections/07-flat.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QuenchedIntermittency

variable {d L : ℕ}

/-- Lemma 9.4 for the translate `b ↦ f(a + b)`. -/
theorem qianG_null_translate (μ : Measure (SkewC2 d)) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f) (hf0 : f 0 ≠ 0) (b : SkewC2 d)
    (hb : -b ∈ μ.support) : μ {a | f (a + b) = 0} = 0 := by
  refine Gauss.qigaussB_null μ hμ (fun a ↦ f (a + b)) ((qianalytic_continuous hf).comp
    (continuous_id.add continuous_const)) (fun x v ↦ ?_) (-b) hb (by simpa using hf0)
  have e : (fun t : ℝ ↦ f (x + t • v + b)) = fun t ↦ f ((x + b) + t • v) := by
    funext t; rw [add_right_comm]
  simp only [e]
  exact qianalytic_line hf (x + b) v

theorem qianG_prod_null (α β : Fin L → Measure (SkewC2 d)) [∀ n, IsProbabilityMeasure (α n)]
    [∀ n, IsProbabilityMeasure (β n)]
    (hα : ∀ n (ℓ : StrongDual ℝ (SkewC2 d)), ∃ v : ℝ≥0, (α n).map ℓ = gaussianReal 0 v)
    (hβ : ∀ n, ∀ᵐ y ∂(β n), y ∈ (α n).support) {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hf0 : f 0 ≠ 0) :
    (((Measure.pi α).map fun a ↦ ∑ n, a n).prod ((Measure.pi β).map fun b ↦ ∑ n, b n))
      {p | f (p.1 + p.2) = 0} = 0 := by
  set μA := (Measure.pi α).map fun a ↦ ∑ n, a n with hμA
  set μB := (Measure.pi β).map fun b ↦ ∑ n, b n with hμB
  have hsumm : Measurable fun a : Fin L → SkewC2 d ↦ ∑ n, a n :=
    Finset.measurable_sum _ fun n _ ↦ measurable_pi_apply n
  have : ∀ n, SigmaFinite (α n) := fun n ↦ IsFiniteMeasure.toSigmaFinite (α n)
  have : ∀ n, SigmaFinite (β n) := fun n ↦ IsFiniteMeasure.toSigmaFinite (β n)
  have : IsProbabilityMeasure μA := by rw [hμA]; infer_instance
  have : IsProbabilityMeasure μB := by rw [hμB]; infer_instance
  have : SFinite μA := by rw [hμA]; infer_instance
  have : SFinite μB := by rw [hμB]; infer_instance
  have hGA (n : Fin L) (ℓ : StrongDual ℝ (SkewC2 d)) :
      QianGCGauss (Measure.pi α) (fun a ↦ ℓ (a n)) := by
    obtain ⟨v, hv⟩ := hα n ℓ
    refine ⟨v, ?_⟩
    rw [← hv, ← (measurePreserving_eval α n).map_eq,
      Measure.map_map ℓ.continuous.measurable (measurable_pi_apply n)]
    rfl
  have hindA : iIndepFun (fun (n : Fin L) (a : Fin L → SkewC2 d) ↦ a n) (Measure.pi α) :=
    iIndepFun_pi (X := fun n ↦ id) fun n ↦ aemeasurable_id
  have hcg := qianG_sum_cgauss (P := Measure.pi α) (Y := fun (n : Fin L) (a : Fin L → SkewC2 d) ↦ a n)
    (fun n ↦ measurable_pi_apply n) hindA hGA
  obtain ⟨hGauss, hmA⟩ := qianG_isGaussian_of_cgauss μA fun ℓ ↦ hcg ℓ
  -- the supports are symmetric
  have hneg (n : Fin L) : (α n).map (fun x ↦ -x) = α n := by
    obtain ⟨hG, hm⟩ := qianG_isGaussian_of_cgauss (α n) (hα n)
    exact qianG_map_neg (α n) hm
  have hβ' (n : Fin L) : ∀ᵐ y ∂(β n), -y ∈ (α n).support := (hβ n).mono fun y hy ↦ by
    have := qianG_support_map (f := fun x : SkewC2 d ↦ -x) continuous_neg measurable_neg hy
    rwa [hneg n] at this
  have hae : ∀ᵐ b ∂(Measure.pi β), ∀ n, -b n ∈ (α n).support :=
    ae_all_iff.2 fun n ↦ (measurePreserving_eval β n).quasiMeasurePreserving.ae (hβ' n)
  have hae2 : ∀ᵐ b ∂(Measure.pi β), -(∑ n, b n) ∈ μA.support := hae.mono fun b hb ↦ by
    have h1 := qianG_support_pi (μ := α) (x := fun n ↦ -b n) hb
    have h2 := qianG_support_map (f := fun a : Fin L → SkewC2 d ↦ ∑ n, a n)
      (continuous_finsetSum _ fun n _ ↦ continuous_apply n) hsumm h1
    simpa [Finset.sum_neg_distrib] using h2
  have hae3 : ∀ᵐ b ∂μB, -b ∈ μA.support :=
    (ae_map_iff hsumm.aemeasurable
      ((Measure.isClosed_support (μ := μA)).preimage continuous_neg).measurableSet).2 hae2
  have hcont : Continuous f := qianalytic_continuous hf
  have hZ : MeasurableSet {p : SkewC2 d × SkewC2 d | f (p.1 + p.2) = 0} :=
    (isClosed_eq (hcont.comp continuous_add) continuous_const).measurableSet
  rw [Measure.prod_apply_symm hZ]
  have hnull : ∀ᵐ b ∂μB, μA ((fun a ↦ (a, b)) ⁻¹' {p : SkewC2 d × SkewC2 d | f (p.1 + p.2) = 0}) = 0 :=
    hae3.mono fun b hb ↦ qianG_null_translate μA hmA hf hf0 b hb
  rw [lintegral_congr_ae hnull]
  simp

end QuenchedIntermittency
