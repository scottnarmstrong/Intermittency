module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import MatrixChaos.Composition.NvNoise.Jets
public import MatrixChaos.Fields.Smooth.SegmentIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import MatrixChaos.Composition.Instance.GaussianSpatial
import MatrixChaos.Tensor.Gradient.GaussianLimit

/-!
# Segment identities in `L²`

If `f (y + w) - f y` is, at every sample, the integral over the segment of `∑ j, w j * f' j`, and
the `f' j` are continuous curves in `L²` of a probability space, then the same identity holds for
the classes in `L²` (Bochner integral).

# Coordinate jets of a smooth Gaussian field in `L²`

The jets of a smooth centred Gaussian field are centred Gaussian, their classes in `L²(P)` are
continuous in the point, hence locally bounded, and locally Lipschitz by the segment identity.
-/

public section

namespace MatrixChaos.NvNoise

section

open MeasureTheory Set
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {d : ℕ}

theorem lp_segment (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (f' : Fin d → EuclideanSpace ℝ (Fin d) → S → ℝ)
    (hm : ∀ j, Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) s => f' j y s))
    (hf : ∀ y, MemLp (f y) 2 μ) (hf' : ∀ j y, MemLp (f' j y) 2 μ)
    (hc : ∀ j, Continuous fun y => (hf' j y).toLp (f' j y))
    (hseg : ∀ y w s, f (y + w) s - f y s = ∫ t in (0 : ℝ)..1, ∑ j, w j * f' j (y + t • w) s)
    (y w : EuclideanSpace ℝ (Fin d)) :
    (hf (y + w)).toLp (f (y + w)) - (hf y).toLp (f y) =
      ∫ t in (0 : ℝ)..1, ∑ j, w j • (hf' j (y + t • w)).toLp (f' j (y + t • w)) := by
  let F (t : ℝ) : Lp ℝ 2 μ := ∑ j, w j • (hf' j (y + t • w)).toLp (f' j (y + t • w))
  have hline : Continuous fun t : ℝ => y + t • w := by fun_prop
  have hFc : Continuous F := continuous_finsetSum _ fun j _ =>
    ((hc j).comp hline).const_smul (w j)
  have hFi : Integrable F (volume.restrict (Ioc (0 : ℝ) 1)) := (hFc.intervalIntegrable 0 1).1
  have hgm : Measurable (Function.uncurry fun (t : ℝ) s => ∑ j, w j * f' j (y + t • w) s) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((hm j).comp (show Measurable fun z : ℝ × S => (y + z.1 • w, z.2) by fun_prop))
  have hgf (t : ℝ) : (fun s => ∑ j, w j * f' j (y + t • w) s) =ᵐ[μ] F t := by
    have he (j : Fin d) : ⇑(w j • (hf' j (y + t • w)).toLp (f' j (y + t • w))) =ᵐ[μ]
        fun s => w j * f' j (y + t • w) s :=
      (Lp.coeFn_smul _ _).trans (((hf' j _).coeFn_toLp).mono fun _ h => congrArg (w j * ·) h)
    refine ((Lp.coeFn_finsetSum _ _).trans ?_).symm
    filter_upwards [ae_all_iff.2 he] with s hs
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hs j
  have heq := Fields.Smooth.ae_integral_l2_apply hFi hgm hgf
  rw [← intervalIntegral.integral_of_le zero_le_one] at heq
  refine Lp.ext ?_
  filter_upwards [heq, Lp.coeFn_sub ((hf (y + w)).toLp (f (y + w))) ((hf y).toLp (f y)),
    (hf (y + w)).coeFn_toLp, (hf y).coeFn_toLp] with s h₁ h₂ h₃ h₄
  rw [h₂, Pi.sub_apply, h₃, h₄, h₁, hseg, intervalIntegral.integral_of_le zero_le_one]

end

section

open MeasureTheory ProbabilityTheory Filter Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ} [IsProbabilityMeasure P]

theorem gaussian_jet (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (a : Idx d) :
    IsGaussianProcess (fun (y : EuclideanSpace ℝ (Fin d)) ω => jet X a ω y) P ∧
      ∀ y, ∫ ω, jet X a ω y ∂P = 0 := by
  obtain ⟨h1, h2⟩ := compGaussian_iteratedFDeriv hg hm hs a.1
  exact ⟨h1.comp_right fun y => ((a.2.1, fun k => EuclideanSpace.single (a.2.2 k) 1), y),
    fun y => h2 a.2.1 y _⟩

theorem memLp_jet (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (a : Idx d) (y : EuclideanSpace ℝ (Fin d)) : MemLp (fun ω => jet X a ω y) 2 P :=
  ((gaussian_jet hg hm hs a).1.hasGaussianLaw_eval y).memLp_two


theorem continuous_toLp_jet
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (a : Idx d) :
    Continuous fun y => (memLp_jet hg hm hs a y).toLp (fun ω => jet X a ω y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine tendsto_iff_seq_tendsto.2 fun z hz => ?_
  obtain ⟨hy, hlim⟩ := Tensor.gaussian_seq_memLp_tendsto_of_ae
    ((gaussian_jet hg hm hs a).1.comp_right z) (fun n => (gaussian_jet hg hm hs a).2 (z n))
    (Eventually.of_forall fun ω => ((contDiff_jet hs a ω).continuous.tendsto y).comp hz)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => memLp_jet hg hm hs a (z n)) _ hy).2 hlim

theorem exists_norm_toLp_jet_le
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (a : Idx d) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖y‖ ≤ R →
      ‖(memLp_jet hg hm hs a y).toLp (fun ω => jet X a ω y)‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
    (continuous_toLp_jet hg hm hs a).continuousOn
  exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y (by simpa using hy)).trans (le_max_left _ _)⟩

/-- Jets with measurable evaluations are jointly measurable in the point and the sample. -/
theorem measurable_jet_uncurry (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y) (a : Idx d) :
    Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) ω => jet X a ω y) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => (contDiff_jet hs a ω).continuous) (hJm a)

theorem exists_lipschitz_toLp_jet
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y) (a : Idx d) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y y', ‖y‖ ≤ R → ‖y'‖ ≤ R →
      ‖(memLp_jet hg hm hs a y').toLp (fun ω => jet X a ω y') -
        (memLp_jet hg hm hs a y).toLp (fun ω => jet X a ω y)‖ ≤ L * ‖y' - y‖ := by
  choose B hB0 hB using fun j => exists_norm_toLp_jet_le hg hm hs (Idx.next j a) R
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB0 j, fun y y' hy hy' => ?_⟩
  have hseg := lp_segment (fun y ω => jet X a ω y) (fun j y ω => jet X (Idx.next j a) ω y)
    (fun j => measurable_jet_uncurry hs hJm _) (memLp_jet hg hm hs a)
    (fun j => memLp_jet hg hm hs _) (fun j => continuous_toLp_jet hg hm hs _)
    (fun y w ω => jet_segment hs a ω y w) y (y' - y)
  rw [add_sub_cancel] at hseg
  rw [hseg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (∑ j, B j) * ‖y' - y‖) ?_).trans
    (by simp)
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hyt : ‖y + t • (y' - y)‖ ≤ R := by
    have : y + t • (y' - y) = (1 - t) • y + t • y' := by module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg y, norm_nonneg y']
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_comm (B j) _ ▸ mul_le_mul ((PiLp.norm_apply_le (y' - y) j).trans' (by simp))
    (hB j _ hyt) (norm_nonneg _) (norm_nonneg _)

end

end MatrixChaos.NvNoise
