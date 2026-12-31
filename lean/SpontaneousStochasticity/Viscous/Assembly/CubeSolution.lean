module

public import SpontaneousStochasticity.Viscous.Assembly.CubeForms
public import SpontaneousStochasticity.Viscous.Assembly.Stream
import SpontaneousStochasticity.Viscous.Assembly.Coercive
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.ContinuousCoeffResolvent
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Continuous dependence of the zero-trace scalar solution -/

public section

namespace SpontaneousStochasticity.Viscous

open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open DivergenceFormProcess.Form Filter Homogenization Set ZeroTraceSobolev
open scoped Matrix.Norms.Elementwise RealInnerProductSpace Topology

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)}

/-- A positive viscosity and a continuous coefficient on the closed domain with
that constant symmetric part. -/
abbrev ViscousCubeCoefficient (Q : Set (Vec d)) :=
  {p : {v : ℝ // 0 < v} × C(closure Q, Mat d) //
    ∀ x, symmPart (p.2 x) = p.1.1 • (1 : Mat d)}

local instance : NormedAddCommGroup (ZeroTraceSobolev Q →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace ℝ (ZeroTraceSobolev Q →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (ZeroTraceSobolev Q →L[ℝ] ZeroTraceSobolev Q →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The extension of a restricted coefficient by its symmetric part off the closed domain. -/
def viscousCubeCoefficientField (p : ViscousCubeCoefficient Q) : CoeffField d := by
  classical
  exact fun x => if hx : x ∈ closure Q then p.1.2 ⟨x, hx⟩ else p.1.1.1 • (1 : Mat d)

theorem viscousCubeCoefficientField_apply (p : ViscousCubeCoefficient Q)
    {x : Vec d} (hx : x ∈ closure Q) :
    viscousCubeCoefficientField p x = p.1.2 ⟨x, hx⟩ := by
  unfold viscousCubeCoefficientField
  exact dite_eq_left hx

private theorem viscousCubeCoefficientField_symm (p : ViscousCubeCoefficient Q) (x : Vec d) :
    symmPart (viscousCubeCoefficientField p x) = p.1.1.1 • (1 : Mat d) := by
  by_cases hx : x ∈ closure Q
  · rw [viscousCubeCoefficientField_apply p hx]
    exact p.2 _
  · rw [viscousCubeCoefficientField, dite_eq_right hx]
    apply DivergenceFormProcess.Decay.symmPart_scalar_add_skew (K := 0)
    · rw [add_zero]
    · ext i j
      simp [matTranspose]

private theorem viscousCubeCoefficientField_continuousOn (p : ViscousCubeCoefficient Q) :
    ContinuousOn (fun x => viscousCubeCoefficientField p x - p.1.1.1 • (1 : Mat d))
      (closure Q) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (closure Q).domRestrict
      (fun x => viscousCubeCoefficientField p x - p.1.1.1 • (1 : Mat d)) =
      fun x => p.1.2 x - p.1.1.1 • (1 : Mat d) := by
    funext x
    exact congrArg (· - _) (viscousCubeCoefficientField_apply p x.2)
  rw [heq]
  exact p.1.2.continuous.sub continuous_const

private theorem cubeCoefficientEllipticity (hQ : IsOpenBoundedConvexDomain Q)
    (p : ViscousCubeCoefficient Q) :
    IsEllipticFieldOn p.1.1.1
      (domainEllipticUpper hQ p.1.1.2 (viscousCubeCoefficientField_symm p)
        (viscousCubeCoefficientField_continuousOn p)) Q (viscousCubeCoefficientField p) :=
  isEllipticFieldOn_domainEllipticUpper hQ p.1.1.2
    (viscousCubeCoefficientField_symm p) (viscousCubeCoefficientField_continuousOn p)

private def cubeParameterForm (hQ : IsOpenBoundedConvexDomain Q) (lam : ℝ)
    (p : ViscousCubeCoefficient Q) :=
  shiftedBilin (cubeCoefficientEllipticity hQ p) lam

private theorem continuous_cubeParameterForm (hQ : IsOpenBoundedConvexDomain Q)
    [CompactSpace (closure Q)] (lam : ℝ) :
    Continuous (cubeParameterForm hQ lam) := by
  let : SeminormedAddCommGroup C(closure Q, Mat d) :=
    ContinuousMap.instSeminormedAddCommGroup
  obtain ⟨C, hC, hbound⟩ := viscousCube_shiftedBilin_sub_norm_le d
  have hproj : Continuous (fun p : ViscousCubeCoefficient Q => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (cubeParameterForm hQ lam) (𝓝 p) (𝓝 (cubeParameterForm hQ lam p))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun q : ViscousCubeCoefficient Q => C * dist q.1.2 p.1.2)
      (𝓝 p) (𝓝 (C * dist p.1.2 p.1.2)) :=
    ((continuous_const (y := C)).mul (hproj.dist (continuous_const (y := p.1.2)))
      ).continuousAt
  refine squeeze_zero (g := fun q => C * dist q.1.2 p.1.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · rw [dist_eq_norm]
    apply hbound (cubeCoefficientEllipticity hQ q) (cubeCoefficientEllipticity hQ p)
      (c := dist q.1.2 p.1.2) dist_nonneg _ lam
    intro x hx
    rw [viscousCubeCoefficientField_apply q (subset_closure hx),
      viscousCubeCoefficientField_apply p (subset_closure hx), ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := q.1.2) (g := p.1.2)
      (⟨x, subset_closure hx⟩ : closure Q)
  · simpa only [dist_self, mul_zero] using ht

variable [NeZero d]

private theorem cubeParameterForm_coercive (hQ : IsOpenBoundedConvexDomain Q)
    {lam : ℝ} (hlam : 0 ≤ lam) (p : ViscousCubeCoefficient Q) :
    IsCoercive (cubeParameterForm hQ lam p) := by
  obtain ⟨C, hC, hb⟩ := viscousCube_shiftedBilin_coercive_bound hQ
  exact ⟨p.1.1.1 / C, div_pos p.1.1.2 hC, hb p.1.1.2 hlam _⟩

/-- The variational Dirichlet solution at every nonnegative shift and every scalar load. -/
def viscousCubeSolution (hQ : IsOpenBoundedConvexDomain Q) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ViscousCubeCoefficient Q) (F : ScalarL2 Q) : ZeroTraceSobolev Q :=
  coerciveFormSolution (cubeParameterForm_coercive hQ hlam p)
    ((toL2 (U := Q)).adjoint F)

theorem viscousCubeSolution_weak (hQ : IsOpenBoundedConvexDomain Q) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ViscousCubeCoefficient Q) (F : ScalarL2 Q) :
    IsAlphaShiftedWeakSolution (viscousCubeCoefficientField p) Q lam F
      (viscousCubeSolution hQ hlam p F) := by
  intro v
  rw [← shiftedBilin_apply (cubeCoefficientEllipticity hQ p)]
  change cubeParameterForm hQ lam p (coerciveFormSolution _ _) v = _
  rw [coerciveFormSolution_spec, ContinuousLinearMap.adjoint_inner_left]

theorem viscousCubeSolution_weak_unique (hQ : IsOpenBoundedConvexDomain Q)
    {lam : ℝ} (hlam : 0 ≤ lam) (p : ViscousCubeCoefficient Q) {F : ScalarL2 Q}
    {u : ZeroTraceSobolev Q}
    (hu : IsAlphaShiftedWeakSolution (viscousCubeCoefficientField p) Q lam F u) :
    u = viscousCubeSolution hQ hlam p F := by
  unfold viscousCubeSolution
  apply coerciveFormSolution_unique
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (shiftedBilin_apply (cubeCoefficientEllipticity hQ p) lam u v).trans (hu v)

/-- Viscosity, restricted coefficient and the scalar load can all vary jointly. -/
theorem continuous_viscousCubeSolution (hQ : IsOpenBoundedConvexDomain Q)
    [CompactSpace (closure Q)] {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (fun p : ViscousCubeCoefficient Q × ScalarL2 Q =>
      viscousCubeSolution hQ hlam p.1 p.2) := by
  obtain ⟨C, hC, hb⟩ := viscousCube_shiftedBilin_coercive_bound hQ
  unfold viscousCubeSolution
  apply continuous_coerciveFormSolution ((continuous_cubeParameterForm hQ lam).comp continuous_fst)
    ((toL2 (U := Q)).adjoint.continuous.comp continuous_snd)
    (c := fun p => p.1.1.1.1 / C)
  · exact (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst))).div_const C
  · exact fun p => div_pos p.1.1.1.2 hC
  · exact fun p => hb p.1.1.1.2 hlam (cubeCoefficientEllipticity hQ p.1)

end

end SpontaneousStochasticity.Viscous
