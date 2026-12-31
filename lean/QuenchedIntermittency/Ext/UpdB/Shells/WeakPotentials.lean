module

public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import SpontaneousStochasticity.Compare.WeakCompactness

/-!
# Compactness for bounded shell potentials

The weak compactness step in Step A1 of `sections/13-bshells.tex`.
A positive Gaussian weight converts the potential bounds to bounds in
a Hilbert space over a probability measure. Compactly supported tests
can absorb the inverse of the weight.
-/

public section

open MeasureTheory ProbabilityTheory Filter Homogenization
open scoped ENNReal NNReal Topology

namespace QuenchedIntermittency

/-- A uniformly bounded sequence of Hilbert-valued fields on Euclidean space has
a subsequence converging against all compactly supported continuous tests.
The limit retains the almost-everywhere bound. -/
theorem exists_shellPotential_weak_subseq {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℕ → Vec d → E) (M : ℝ≥0)
    (hT : ∀ n, AEStronglyMeasurable (T n) volume)
    (hbound : ∀ n, ∀ᵐ x ∂volume, ‖T n x‖ ≤ (M : ℝ)) :
    ∃ (U : Vec d → E) (τ : ℕ → ℕ), StrictMono τ ∧ AEStronglyMeasurable U volume ∧
      (∀ᵐ x ∂volume, ‖U x‖ ≤ (M : ℝ)) ∧
      ∀ ψ : Vec d → E, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun n ↦ ∫ x, inner ℝ (ψ x) (T (τ n) x)) atTop (𝓝 (∫ x, inner ℝ (ψ x) (U x))) := by
  let w (x : Vec d) := ∏ i, gaussianPDFReal 0 1 (x i)
  have hw (x : Vec d) : 0 < w x := Finset.prod_pos fun i _ ↦
    gaussianPDFReal_pos 0 1 (x i) one_ne_zero
  have hwc : Continuous w := by
    refine continuous_finsetProd _ fun i _ ↦ ?_
    unfold gaussianPDFReal
    fun_prop
  let μ : Measure (Vec d) := volume.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hwint : Integrable w volume :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) fun _ ↦ integrable_gaussianPDFReal 0 1
  have : IsProbabilityMeasure μ := by
    constructor
    rw [show μ Set.univ = ∫⁻ x, ENNReal.ofReal (w x) from by rw [withDensity_apply _ .univ, Measure.restrict_univ],
      ← ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun x ↦ (hw x).le)]
    simp only [w, integral_fintype_prod_volume_eq_pow, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      one_pow, ENNReal.ofReal_one]
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvol : volume ≪ μ :=
    withDensity_absolutelyContinuous' hwc.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ ne_of_gt (ENNReal.ofReal_pos.mpr (hw x)))
  have hLp (n : ℕ) : MemLp (T n) 2 μ :=
    (memLp_top_of_bound ((hT n).mono_ac hμ) M (hμ.ae_le (hbound n))).mono_exponent le_top
  let v (n : ℕ) := (hLp n).toLp (T n)
  have hv (n : ℕ) : eLpNorm (v n) ⊤ μ ≤ (M : ℝ≥0∞) := by
    rw [eLpNorm_congr_ae (hLp n).coeFn_toLp, ← ENNReal.ofReal_coe_nnreal]
    rw [eLpNorm_exponent_top ((hT n).mono_ac hμ)]
    exact eLpNormEssSup_le_of_ae_bound (hμ.ae_le (hbound n))
  obtain ⟨U, τ, hτ, hU, hUM, hweak⟩ :=
    SpontaneousStochasticity.Compare.exists_comparison_weakL2_subseq_preserving_moment le_top v M hv
  refine ⟨U, τ, hτ, hU.aestronglyMeasurable.mono_ac hvol, ?_, ?_⟩
  · rw [eLpNorm_exponent_top hU.aestronglyMeasurable] at hUM
    apply hvol.ae_le
    filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := (U : Vec d → E))] with x hx
    rw [← ENNReal.ofReal_coe_nnreal] at hUM
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).1 (hx.trans hUM)
  · intro ψ hψ hψc
    let ψw (x : Vec d) : E := (w x)⁻¹ • ψ x
    have hψw : Continuous ψw := (hwc.inv₀ fun x ↦ (hw x).ne').smul hψ
    have hψwc : HasCompactSupport ψw := hψc.smul_left
    obtain ⟨K, hK⟩ := hψwc.isCompact.exists_bound_of_continuousOn hψw.continuousOn
    have hψLp : MemLp ψw 2 μ := by
      apply MemLp.of_bound hψw.aestronglyMeasurable (max K 0)
      apply ae_of_all
      intro x
      by_cases hx : x ∈ tsupport ψw
      · exact (hK x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right _ _
    let p := hψLp.toLp ψw
    have hpair (f : Vec d → E) (F : Lp E 2 μ) (hF : F =ᵐ[μ] f) :
        innerSL ℝ p F = ∫ x, inner ℝ (ψ x) (f x) := by
      rw [innerSL_apply_apply, L2.inner_def]
      calc
        _ = ∫ x, inner ℝ (ψw x) (f x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hψLp.coeFn_toLp, hF] with x hp hx
          rw [hp, hx]
        _ = _ := by
          rw [integral_withDensity_eq_integral_toReal_smul hwc.measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          apply integral_congr_ae
          apply ae_of_all
          intro x
          change (ENNReal.ofReal (w x)).toReal • inner ℝ (ψw x) (f x) = _
          rw [ENNReal.toReal_ofReal (hw x).le]
          simp only [ψw, real_inner_smul_left, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hw x).ne',
            one_mul]
    have hlim := hweak (innerSL ℝ p)
    simp_rw [hpair (T (τ _)) (v (τ _)) ((hLp (τ _)).coeFn_toLp),
      hpair U U Filter.EventuallyEq.rfl] at hlim
    exact hlim

end QuenchedIntermittency
