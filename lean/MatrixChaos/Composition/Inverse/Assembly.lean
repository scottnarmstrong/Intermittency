module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Composition.Driver.Euler
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Measurable modifications of the forward flow -/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Replace a forward version by the identity on the exceptional measurable null set
where the sample maps may fail to be diffeomorphisms. -/
theorem exists_isCompFlow_modification {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
    {F : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hm : ∀ s t x, Measurable fun ω => F s t ω x)
    (hF : ∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 ω p.2.2)
      {p | p.1 ≤ p.2.1})
    (hJ : ∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => J p.1 p.2.1 ω p.2.2)
      {p | p.1 ≤ p.2.1})
    (hDF : ∀ ω s t, s ≤ t → ∀ x, HasFDerivAt (F s t ω) (J s t ω x) x)
    (hlim : ∀ s t, s ≤ t → ∀ x, MemLp (fun ω => F s t ω x) 2 P ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - F s t ω x) 2 P)
        atTop (𝓝 0))
    (hdiffeo : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ContDiff ℝ 1 (F s t ω) ∧
      Function.Bijective (F s t ω) ∧ ContDiff ℝ 1 (Function.invFun (F s t ω))) :
    ∃ φ, IsCompFlow P W g φ ∧ ∀ᵐ ω ∂P, ∀ s t x, φ s t ω x = F s t ω x := by
  classical
  obtain ⟨S, hSae, hgood⟩ := eventually_iff_exists_mem.mp hdiffeo
  obtain ⟨U, hU, hUm, hU0⟩ := exists_measurable_superset P Sᶜ
  have hnull : P U = 0 := hU0.trans (mem_ae_iff.mp hSae)
  let φ (s t : ℝ≥0) (ω : Ω) (x : E d) := if ω ∈ U then x else F s t ω x
  have hae : ∀ᵐ ω ∂P, ∀ s t x, φ s t ω x = F s t ω x := by
    have hn : ∀ᵐ ω ∂P, ω ∉ U := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hnull
    filter_upwards [hn] with ω hω s t x
    exact ite_eq_right hω
  refine ⟨φ, ?_, hae⟩
  constructor
  · intro s t x
    exact measurable_const.piecewise hUm (hm s t x)
  · intro s t hst x
    obtain ⟨hLp, ht⟩ := hlim s t hst x
    have he : (fun ω => φ s t ω x) =ᵐ[P] fun ω => F s t ω x :=
      hae.mono fun ω hω => hω s t x
    exact ⟨hLp.ae_eq he.symm, ht.congr fun n =>
      eLpNorm_congr_ae (he.mono fun ω hω => congrArg (fun z => compEulerFlow W g s t (2 ^ n) ω x - z) hω.symm)⟩
  · intro s t hst ω
    by_cases hω : ω ∈ U
    · have he : φ s t ω = id := funext fun _ => ite_eq_left hω
      rw [he]
      have hi : Function.invFun (@id (E d)) = id :=
        Function.invFun_eq_of_injective_of_rightInverse Function.injective_id (fun _ => rfl)
      rw [hi]
      exact ⟨contDiff_id, Function.bijective_id, contDiff_id⟩
    · have he : φ s t ω = F s t ω := funext fun _ => ite_eq_right hω
      rw [he]
      exact hgood ω (not_not.mp (mt (fun hn => hU hn) hω)) s t hst
  · intro ω
    by_cases hω : ω ∈ U
    · simpa only [φ, ite_eq_left hω, Function.comp_def] using (continuous_snd.comp continuous_snd).continuousOn
    · simpa only [φ, ite_eq_right hω] using hF ω
  · intro ω
    let basis := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let M : (E d →L[ℝ] E d) → Matrix (Fin d) (Fin d) ℝ :=
      fun A => LinearMap.toMatrix basis basis (A : E d →ₗ[ℝ] E d)
    have hM : Continuous M := by
      apply continuous_matrix
      intro i j
      simp only [M, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      exact (LinearMap.continuous_of_finiteDimensional (basis.coord i)).comp
        (ContinuousLinearMap.apply ℝ (E d) (basis j)).continuous
    by_cases hω : ω ∈ U
    · have he (s t : ℝ≥0) : φ s t ω = id := funext fun _ => ite_eq_left hω
      simp only [he, jacobian_eq_toMatrix_fderiv, fderiv_id]
      exact continuousOn_const
    · have he (s t : ℝ≥0) : φ s t ω = F s t ω := funext fun _ => ite_eq_right hω
      refine (hM.comp_continuousOn (hJ ω)).congr ?_
      intro p hp
      dsimp only [Function.comp_apply]
      rw [he, jacobian_eq_toMatrix_fderiv, (hDF ω p.1 p.2.1 hp p.2.2).fderiv]

end MatrixChaos
