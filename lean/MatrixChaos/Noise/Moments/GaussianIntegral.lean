module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Energy.Sub.SpatialIntegral

/-! A spatial integral of a jointly measurable Gaussian field is Gaussian.
The integral belongs to the closed linear span of the field in (L^2(P)).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MatrixChaos.Noise

private theorem toLp_spatialIntegral_mem_closure_span {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} [IsFiniteMeasure μ] {D : Ω → S → ℝ}
    (hD : MemLp (Function.uncurry D) 2 (P.prod μ))
    (hf : ∀ x, MemLp (fun ω => D ω x) 2 P)
    (hi : MemLp (fun ω => ∫ x, D ω x ∂μ) 2 P) :
    hi.toLp _ ∈ (Submodule.span ℝ (Set.range fun x => (hf x).toLp _)).topologicalClosure := by
  let V := Submodule.span ℝ (Set.range fun x => (hf x).toLp (fun ω => D ω x))
  change hi.toLp _ ∈ V.topologicalClosure
  rw [← V.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
  intro g hg
  rw [L2.inner_def]
  have hsection (x : S) : (∫ ω, D ω x * g ω ∂P) = 0 := by
    have hgx := (Submodule.mem_orthogonal V g).1 hg ((hf x).toLp _)
      (Submodule.subset_span (Set.mem_range_self x))
    rw [L2.inner_def] at hgx
    rw [← hgx]
    apply integral_congr_ae
    filter_upwards [(hf x).coeFn_toLp] with ω hω
    simp [hω, mul_comm]
  have hgLp := (Lp.memLp g).comp_fst μ
  have hm : Integrable (fun z : Ω × S => D z.1 z.2 * g z.1) (P.prod μ) :=
    (hD.fun_mul (r := 1) hgLp).integrable le_rfl
  calc
    _ = ∫ ω, ∫ x, D ω x * g ω ∂μ ∂P := by
      apply integral_congr_ae
      filter_upwards [hi.coeFn_toLp] with ω hω
      simp [hω, integral_mul_const, mul_comm]
    _ = ∫ x, ∫ ω, D ω x * g ω ∂P ∂μ := integral_integral_swap hm
    _ = 0 := by simp only [hsection, integral_zero]

/-- Integrating a square-integrable jointly Gaussian real field in its spatial parameter
over a finite measure space produces a square-integrable Gaussian random variable. -/
theorem hasGaussianLaw_noiseSpatialIntegral {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} [IsFiniteMeasure μ] {D : Ω → S → ℝ}
    (hm : Measurable (Function.uncurry D)) (hD : MemLp (Function.uncurry D) 2 (P.prod μ))
    (hG : IsGaussianProcess (fun x ω => D ω x) P) :
    HasGaussianLaw (fun ω => ∫ x, D ω x ∂μ) P := by
  classical
  let J (ω : Ω) := ∫ x, D ω x ∂μ
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hi : MemLp J 2 P := by
    simpa only [htwo] using (Energy.memLp_spatialIntegral (q := 2) one_le_two hm
      (by rwa [htwo])).1
  let hLp (x : S) : MemLp (fun ω => D ω x) 2 P := (hG.hasGaussianLaw_eval x).memLp_two
  let F (x : S) := (hLp x).toLp (fun ω => D ω x)
  let V := Submodule.span ℝ (Set.range F)
  have hc : hi.toLp J ∈ closure (V : Set (Lp ℝ 2 P)) :=
    toLp_spatialIntegral_mem_closure_span hD hLp hi
  obtain ⟨Z, hZ, hlim⟩ := mem_closure_iff_seq_limit.1 hc
  have hg (n : ℕ) : HasGaussianLaw (Z n : Ω → ℝ) P := by
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hZ n)
    have hsum : (fun ω => ∑ x ∈ a.support, a x • D ω x) =ᵐ[P] (Z n : Ω → ℝ) := by
      have hsmul (x : S) : ((a x • F x : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
          fun ω => a x • D ω x :=
        (Lp.coeFn_smul _ _).trans ((hLp x).coeFn_toLp.const_smul _)
      rw [← ha, Finsupp.sum]
      filter_upwards [(Lp.coeFn_finsetSum a.support _).trans
        (eventuallyEq_sum fun x _ => hsmul x)] with ω hω
      rw [hω, Finset.sum_apply]
    exact ((hG.smul a).hasGaussianLaw_fun_sum (I := a.support)).congr hsum
  have hproc (n : ℕ) : IsGaussianProcess (fun (_ : Unit) ω => Z n ω) P := by
    refine ⟨fun I => ?_⟩
    exact (hg n).map (ContinuousLinearMap.pi fun _ : I => ContinuousLinearMap.id ℝ ℝ)
  have hlim' : Tendsto (fun n => eLpNorm ((Z n : Ω → ℝ) - J) 2 P) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (Z n : Ω → ℝ))
      (fun n => Lp.memLp (Z n)) J hi).1
    simpa only [Lp.toLp_coeFn] using hlim
  exact (isGaussianProcess_of_tendstoInL2 hproc (fun _ => hi) (fun _ => hlim')).hasGaussianLaw_eval ()

end MatrixChaos.Noise
