module

public import QuenchedIntermittency.Frozen.Defs.SkewC2
public import QuenchedIntermittency.Flat.AN.Gaussian.Limit
public import QuenchedIntermittency.Flat.Banach.Closed
public import QuenchedIntermittency.Flat.Banach.Measurable
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Independent sums of Gaussian elements of `𝓑`

If the finitely many summands `Y_n` of `Σ_n Y_n` are independent elements of `𝓑 = SkewC2 d`, all of whose
continuous linear functionals are centred Gaussian, then so are those of the sum (`qianG_sum_cgauss`),
and a probability measure on `𝓑` all of whose functionals are centred Gaussian is a centred Gaussian
measure (`qianG_isGaussian_of_cgauss`).
Source: *Quenched intermittency*, `sections/07-flat.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A probability measure on `𝓑` all of whose functionals are centred Gaussian is a centred Gaussian
measure. -/
theorem qianG_isGaussian_of_cgauss (μ : Measure (SkewC2 d)) [IsProbabilityMeasure μ]
    (h : ∀ ℓ : StrongDual ℝ (SkewC2 d), ∃ v : ℝ≥0, μ.map ℓ = gaussianReal 0 v) :
    IsGaussian μ ∧ ∫ x, x ∂μ = 0 := by
  have hG : IsGaussian μ := isGaussian_of_map_eq_gaussianReal fun ℓ ↦
    (h ℓ).elim fun v hv ↦ ⟨0, v, hv⟩
  refine ⟨hG, SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_⟩
  refine (IsGaussian.integral_dual (E := SkewC2 d) (μ := μ) ℓ).symm.trans ?_
  obtain ⟨v, hv⟩ := h ℓ
  have e := integral_map (μ := μ) ℓ.continuous.measurable.aemeasurable (f := fun x : ℝ ↦ x)
    aestronglyMeasurable_id
  rw [← e, hv, integral_id_gaussianReal]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} {Y : Fin L → Ω → SkewC2 d}

/-- The functionals of an independent sum of Gaussian elements of `𝓑` are centred Gaussian. -/
theorem qianG_sum_cgauss (hm : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hG : ∀ n (ℓ : StrongDual ℝ (SkewC2 d)), QianGCGauss P (fun ω ↦ ℓ (Y n ω)))
    (ℓ : StrongDual ℝ (SkewC2 d)) :
    ∃ v : ℝ≥0, (P.map fun ω ↦ ∑ n, Y n ω).map ℓ = gaussianReal 0 v := by
  have hm' (n : Fin L) : Measurable fun ω ↦ ℓ (Y n ω) := ℓ.continuous.measurable.comp (hm n)
  have hgl (n : Fin L) : HasGaussianLaw (fun ω ↦ ℓ (Y n ω)) P := by
    obtain ⟨v, hv⟩ := hG n ℓ
    exact ⟨(hm' n).aemeasurable, by rw [hv]; infer_instance⟩
  have hind' : iIndepFun (fun n ω ↦ ℓ (Y n ω)) P :=
    hind.comp (fun _ ↦ ℓ) fun _ ↦ ℓ.continuous.measurable
  have hS := (iIndepFun.hasGaussianLaw_fun_sum hgl hind')
  have h0 : ∫ ω, ∑ n, ℓ (Y n ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun n _ ↦ (hgl n).integrable]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    obtain ⟨v, hv⟩ := hG n ℓ
    have e := integral_map (μ := P) (hm' n).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [← e, hv, integral_id_gaussianReal]
  refine ⟨Var[fun ω ↦ ∑ n, ℓ (Y n ω); P].toNNReal, ?_⟩
  rw [Measure.map_map ℓ.continuous.measurable (Finset.measurable_sum _ fun n _ ↦ hm n)]
  have : (⇑ℓ ∘ fun ω ↦ ∑ n, Y n ω) = fun ω ↦ ∑ n, ℓ (Y n ω) := by funext ω; simp
  rw [this, hS.map_eq_gaussianReal]
  congr 1

end QuenchedIntermittency
