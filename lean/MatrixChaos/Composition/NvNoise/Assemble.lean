module

public import MatrixChaos.Composition.NvNoise.Jets
public import MatrixChaos.Composition.NvNoise.ProfSegment
public import MatrixChaos.Composition.NvNoise.Space
public import MatrixChaos.Frozen.Defs.IsCompNoise
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# From scalar coordinates to the vector noise

Scalar fields `Z i u x` with the properties of the coordinates of `IsCompNoise` give the vector
field `W u ω x = (Z i u x ω)_i`.

# A noise from a smooth Gaussian field with the covariance `Q`

If `X i x` is a centred Gaussian field, measurable at every point, smooth at every sample, with
`E[X_i(x) X_k(y)] = Q(x - y)_{ik}`, then an `IsCompNoise` for `Q` exists: the field is realized as an
isonormal process on the closed span of the profiles `prof`, with the exponential time law.
-/

public section

namespace MatrixChaos.NvNoise

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem isCompNoise_of_scalar (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin d → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (hm : ∀ i u x, Measurable (Z i u x))
    (hg : IsGaussianProcess (fun p : Fin d × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Z p.1 p.2.1 p.2.2) P)
    (hmean : ∀ i u x, ∫ ω, Z i u x ω ∂P = 0)
    (hc : ∀ i ω x, Continuous fun u => Z i u x ω)
    (hs : ∀ i u ω, ContDiff ℝ (⊤ : ℕ∞) fun x => Z i u x ω)
    (hcov : ∀ i k u u' x y, ∫ ω, Z i u x ω * Z k u' y ω ∂P =
      ∫ r in (0 : ℝ)..(min u u' : ℝ≥0), Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k) :
    IsCompNoise P (fun u ω x => (WithLp.toLp 2 fun i => Z i u x ω :
      EuclideanSpace ℝ (Fin d))) Q := by
  classical
  have hgW : IsGaussianProcess (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω =>
      (WithLp.toLp 2 fun i => Z i p.1 p.2 ω : EuclideanSpace ℝ (Fin d))) P := by
    refine hg.of_isGaussianProcess (F := EuclideanSpace ℝ (Fin d)) fun p => ?_
    let I : Finset (Fin d × ℝ≥0 × EuclideanSpace ℝ (Fin d)) := Finset.univ.image fun i => (i, p)
    let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
          (⟨(i, p), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : I))
    exact ⟨I, L, fun ω => rfl⟩
  refine ⟨fun u x => ?_, hgW, fun u x => ?_, fun ω x => ?_, fun u ω => ?_, fun u u' x y i k => ?_⟩
  · exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => hm i u x)
  · ext i
    have := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d)
      →L[ℝ] ℝ) ((hgW.hasGaussianLaw_eval (u, x)).integrable)
    simpa [hmean] using this.symm
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hc i ω x)
  · exact (contDiff_piLp 2).2 fun i => hs i u ω
  · exact hcov i k u u' x y

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ}

theorem exists_isCompNoise_of_field
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hX : ∀ i x, Measurable (X i x))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hQ : ∀ i k x y, ∫ ω, X i x ω * X k y ω ∂P = Q (x - y) i k) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ IsCompNoise P' W Q := by
  have hJm := measurable_jet hs hX
  obtain ⟨Ω', m, P', Z, hP', hZm, hZg, hZ0, hZcov, hZc, hZs, -⟩ := exists_gaussian_profiles
    (d := d) Idx.next (G := profL2 hg hm hs hJm) (fun a Λ => profL2_holder hg hm hs hJm a Λ)
    (fun a u x v => profL2_segment hg hm hs hJm a u x v)
  exact ⟨Ω', m, P', _, hP', isCompNoise_of_scalar Q (fun i => Z (Idx.zero i))
    (fun i u x => hZm _ u x) (hZg.comp_right fun p : Fin d × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (Idx.zero p.1, p.2)) (fun i u x => hZ0 _ u x) (fun i ω x => hZc _ ω x)
    (fun i u ω => hZs _ u ω) fun i k u u' x y => by
      rw [hZcov, inner_profL2_zero hg hm hs hJm hQ]⟩

end

end MatrixChaos.NvNoise
