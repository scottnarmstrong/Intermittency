module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Common.Gaussian.Law
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Laws of finite-coordinate isonormal fields

Finite lists of Hilbert-space evaluations give jointly Gaussian vectors. Equality of all
kernel inner products gives equality of the laws on the full product measurable space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace MatrixChaos.Fields.Smooth

variable {Ω T H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ} {W : H → Ω → ℝ}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Choosing finitely many Hilbert-space evaluation vectors at each parameter preserves
joint Gaussianity. -/
theorem isGaussianProcess_isonormal_coordinates (hW : IsGaussianProcess W P)
    (g : T → Fin d → H) : IsGaussianProcess (fun t w i => W (g t i) w) P := by
  classical
  refine hW.of_isGaussianProcess fun t => ?_
  let I := Finset.univ.image (g t)
  exact ⟨I, ContinuousLinearMap.pi fun i => .proj ⟨g t i, by simp [I]⟩, fun _ => rfl⟩

private theorem identDistrib_vector_coords {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
    {X Y : Ω → ι → Fin d → ℝ} (i₀ : Fin d)
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hXm : ∀ t i, ∫ w, X w t i ∂P = 0) (hYm : ∀ t i, ∫ w, Y w t i ∂P = 0)
    (hc : ∀ s t i j, ∫ w, X w s i * X w t j ∂P = ∫ w, Y w s i * Y w t j ∂P) :
    IdentDistrib X Y P P := by
  let L : (ι → Fin d → ℝ) →L[ℝ] (ι → Matrix (Fin d) (Fin d) ℝ) :=
    { toFun := fun v t => Matrix.of fun i _ => v t i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun t => continuous_matrix fun i _ =>
        (continuous_apply i).comp (continuous_apply t) }
  have hL : Measurable L := Measurable.of_eval fun t =>
    Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      (measurable_pi_apply i).comp (measurable_pi_apply t)
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (ι → Matrix (Fin d) (Fin d) ℝ) :=
    Pi.borelSpace (X := fun _ : ι => Matrix (Fin d) (Fin d) ℝ)
  have he := Gaussian.identDistrib_pi_of_cov (hX.map_of_measurable L hL) (hY.map_of_measurable L hL)
    (fun t i _ => hXm t i) (fun t i _ => hYm t i) (fun s t i _ j _ => hc s t i j)
  let get (M : ι → Matrix (Fin d) (Fin d) ℝ) (t : ι) (i : Fin d) := M t i i₀
  have hm : Measurable get := Measurable.of_eval fun t =>
    Measurable.of_eval fun i => (measurable_pi_apply i₀).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply t))
  exact he.comp hm

/-- Two isonormal vector fields with the same kernel Gram matrix have identical laws,
including after pointwise almost-sure modifications. -/
theorem identDistrib_isonormal_coordinates [IsProbabilityMeasure P]
    (hW : IsGaussianProcess W P) (hmean : ∀ h, ∫ w, W h w ∂P = 0)
    (hcov : ∀ h k, ∫ w, W h w * W k w ∂P = ⟪h, k⟫_ℝ)
    {g g' : T → Fin d → H} {X Y : T → Ω → Fin d → ℝ} (i₀ : Fin d)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hX : ∀ t i, (fun w => X t w i) =ᵐ[P] W (g t i))
    (hY : ∀ t i, (fun w => Y t w i) =ᵐ[P] W (g' t i))
    (hGram : ∀ s t i j, ⟪g s i, g t j⟫_ℝ = ⟪g' s i, g' t j⟫_ℝ) :
    IdentDistrib (fun w t => X t w) (fun w t => Y t w) P P := by
  have hx := (isGaussianProcess_isonormal_coordinates hW g).congr fun t =>
    (ae_all_iff.2 (hX t)).mono fun _ hw => (funext hw).symm
  have hy := (isGaussianProcess_isonormal_coordinates hW g').congr fun t =>
    (ae_all_iff.2 (hY t)).mono fun _ hw => (funext hw).symm
  refine (identDistrib_iff_forall_finset_identDistrib
    (Measurable.of_eval hXm).aemeasurable (Measurable.of_eval hYm).aemeasurable).2 fun I => ?_
  refine identDistrib_vector_coords i₀ (hx.hasGaussianLaw I) (hy.hasGaussianLaw I)
    (fun t i => (integral_congr_ae (hX t i)).trans (hmean _))
    (fun t i => (integral_congr_ae (hY t i)).trans (hmean _)) ?_
  intro s t i j
  calc
    _ = ⟪g s i, g t j⟫_ℝ := (integral_congr_ae ((hX s i).mul (hX t j))).trans (hcov _ _)
    _ = ⟪g' s i, g' t j⟫_ℝ := hGram s t i j
    _ = _ := ((integral_congr_ae ((hY s i).mul (hY t j))).trans (hcov _ _)).symm

end MatrixChaos.Fields.Smooth
