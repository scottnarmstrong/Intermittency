module

public import QuenchedIntermittency.Flat.NoFlat.Gram
public import QuenchedIntermittency.Ext.Flat.Quotient
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Frozen.Defs.topShellSum
import QuenchedIntermittency.Ext.Flat.GaussianNullity
import QuenchedIntermittency.Flat.NoFlat.Test

/-! # The Gram determinant on a Gaussian-component fibre

The affine-removal estimate makes the translated Gram test nonzero at zero.
Divergence invariance then permits the projected Gaussian zero-set principle.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The Gram test of a divergence-invariant response is almost surely nonzero
on the top-shell fibre if the shell-removal response is within the affine
threshold of Lemma 9.1(c). -/
theorem qinoflat_gaussian_gram_fibre_ae_ne_zero
    (hd : 2 ≤ d) {γ cG : ℝ} (hcG : 0 < cG)
    {M : ABKModel d} (hM : HasGaussianComponent M γ cG)
    {L : ℕ} (hL : 0 < L) (s : SkewC2 d)
    (c : Vec d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    [IsFiniteMeasure (volume.restrict (Metric.ball c (ℓ / 2)))]
    {Φ : SkewC2 d → Fin d → qiLittleHolder d} (hΦ : IsRealAnalytic Φ)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → Φ a = Φ b)
    (hrem : ∑ i, eLpNorm (fun x ↦ Φ (-s) i (qiflatS1_clamp x) - x i) 2
      (volume.restrict (Metric.ball c (ℓ / 2))) ≤
        ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2))) :
    let Q := Metric.ball c (ℓ / 2)
    ∀ᵐ y ∂M.P.toMeasure,
      qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (topShellSum L y - s) i)) ≠ 0 := by
  intro Q
  let f := fun b ↦ qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (b - s) i))
  have hf : IsRealAnalytic f := qinoflat_gram_test_analytic Q hΦ s
  have hf₀ : f 0 ≠ 0 := by
    change qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (0 - s) i)) ≠ 0
    rw [zero_sub]
    exact qinoflat_gram_test_ne_zero c hℓ (Φ (-s)) hrem
  apply qiflat_gaussian_component_topShell_ae_ne_zero hd hcG hM hL hf _ hf₀
  intro a b hab
  have hsub := hinv (a - s) (b - s) (by
    simp only [map_sub, hab])
  exact congrArg (fun v ↦ qinoflat_det Q (fun i ↦ qinoflat_profile Q (v i))) hsub

end QuenchedIntermittency.Flat
