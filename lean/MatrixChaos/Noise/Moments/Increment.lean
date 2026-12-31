module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Law.NullSets

/-! Gaussianity and independence from the augmented past for increments
of a jointly measurable modification of the separable noise. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem gaussian_noiseIncrement_entry (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (s t : ℝ≥0) (i j : Fin d) :
    IsGaussianProcess (fun x ω => (X t ω x - X s ω x) i j) P := by
  classical
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  refine g.of_isGaussianProcess fun x => ?_
  let J : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {(t, x), (s, x)}
  let ev : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i)
  exact ⟨J, ev.comp (ContinuousLinearMap.proj ⟨(t, x), by simp [J]⟩ -
    ContinuousLinearMap.proj ⟨(s, x), by simp [J]⟩), fun ω => rfl⟩

/-- At fixed times, the increments of a modification have the same centred
Gaussian field law, covariance, and independence from the past. -/
theorem noiseIncrement_entry_law (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hX'm : ∀ t x, Measurable fun ω => X' t ω x)
    (hX'eq : ∀ t x, (fun ω => X' t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) :
    let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (X' t ω x - X' s ω x) i j
    IsGaussianProcess (fun x ω => W ω x) P ∧
      Indep (MeasurableSpace.comap W inferInstance)
        (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s) P ∧
      (∀ x, ∫ ω, W ω x ∂P = 0) ∧
      ∀ x y, (∫ ω, W ω x * W ω y ∂P) =
        isoTensor d σS2 σΩ2 i j i j * (kernelK k₀ t x y - kernelK k₀ s x y) := by
  let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (X' t ω x - X' s ω x) i j
  let V (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (X t ω x - X s ω x) i j
  have hWV (x) : (W · x) =ᵐ[P] (V · x) := by
    filter_upwards [hX'eq t x, hX'eq s x] with ω hω hω'
    simp only [W, V, hω, hω']
  have hg := gaussian_noiseIncrement_entry hX s t i j
  refine ⟨hg.congr (fun x => (hWV x).symm), ?_, fun x => ?_, fun x y => ?_⟩
  · have hind := (Indep.sup_nullSets (hX.indep_increments_past s).symm).symm
    refine indep_of_indep_of_le_left hind ?_
    rw [MeasurableSpace.comap_process_pi]
    refine iSup_le fun x => ?_
    have haux : Measurable (W · x) :=
      (((hX'm t x).eval (a := i)).eval).sub (((hX'm s x).eval (a := i)).eval)
    have hV : Measurable[⨆ u, MeasurableSpace.comap
        (fun ω y => X (s + u) ω y - X s ω y) inferInstance] (V · x) := by
      have ht : s + (t - s) = t := add_tsub_cancel_of_le hst
      have h := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_pi_apply x : Measurable (fun f :
          EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ => f x)))
      have H := h.comp (comap_measurable (fun ω y => X (s + (t - s)) ω y - X s ω y))
      rw [ht] at H
      have hle := le_iSup (fun u : ℝ≥0 => MeasurableSpace.comap
        (fun ω y => X (s + u) ω y - X s ω y) inferInstance) (t - s)
      exact H.mono (by simpa only [ht] using hle) le_rfl
    let : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
    have H := measurable_sup_nullSets_of_ae_eq (P := P)
      (iSup_le fun u => (Measurable.of_eval (fun y =>
        (hX.measurable (s + u) y).sub (hX.measurable s y))).comap_le)
      haux hV (hWV x)
    exact H.comap_le
  · rw [integral_congr_ae (hWV x)]
    have hi (r : ℝ≥0) : Integrable (fun ω => X r ω x i j) P :=
      (((hX.gaussian.hasGaussianLaw_eval (r, x)).map_fun
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i)))).integrable
    simp only [V, Matrix.sub_apply]
    rw [integral_sub (hi t) (hi s), hX.centred, hX.centred, sub_zero]
  · change (∫ ω, W ω x * W ω y ∂P) = _
    calc
      _ = ∫ ω, V ω x * V ω y ∂P := integral_congr_ae ((hWV x).mul (hWV y))
      _ = _ := hX.integral_increment_mul hst x y i j i j

end MatrixChaos.Noise
