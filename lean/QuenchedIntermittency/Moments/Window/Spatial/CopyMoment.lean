module

public import IntermittentField.Exponents.Joining.Copy.Shell
import QuenchedIntermittency.Moments.Window.Spatial.Holder
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Hölder on the joining law

The two errors have the same marginal law as the single-field errors in
Step 2, while the oscillation is taken on the copied solution.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- After applying the conditional window bound, the summand indexed by
one annulus is bounded by the oscillation moment on that annulus's enlarged cube, with free
Hölder exponents. All moment hypotheses use the original shell law. -/
theorem qiwin_copy_moment_of_exponents {d : ℕ} (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {ι : Type*} [Fintype ι] (hr : Fintype.card ι ≤ 2) {s α β r₀ : ℝ} (hs : 0 ≤ s) (hα : 0 < α)
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hsum : r₀ + (α + (β + β)) = 1)
    {G : ι → (ℤ → ShellField d) → ℝ≥0∞} {Z Z' O : (ℤ → ShellField d) → ℝ≥0∞}
    (hG : ∀ a, AEMeasurable (G a) M.P.toMeasure) (hZ : AEMeasurable Z M.P.toMeasure)
    (hZ' : AEMeasurable Z' M.P.toMeasure) (hO : AEMeasurable O M.P.toMeasure)
    {B : ℝ≥0∞} (hgm : ∀ a, ∫⁻ ω, G a ω ^ (2 / α) ∂M.P.toMeasure ≤ (3 : ℝ≥0∞) ^ (2 / α))
    (hzm : ∫⁻ ω, Z ω ^ (2 * s / β) ∂M.P.toMeasure ≤ B ^ (2 * s / β))
    (hzm' : ∫⁻ ω, Z' ω ^ (2 * s / β) ∂M.P.toMeasure ≤ B ^ (2 * s / β)) :
    (∫⁻ q, (∏ a, G a q.1) * (Z q.1 * Z' q.2) ^ (2 * s) * O q.2 ^ s ∂exjLaw M l Q) ≤
      (3 : ℝ≥0∞) ^ Fintype.card ι * B ^ (4 * s) *
        (∫⁻ ω, O ω ^ (s / r₀) ∂M.P.toMeasure) ^ r₀ := by
  let μ := exjLaw M l Q
  have hf : MeasurePreserving Prod.fst μ M.P.toMeasure := ⟨measurable_fst, exjLaw_map_fst M l Q⟩
  have hg : MeasurePreserving Prod.snd μ M.P.toMeasure := ⟨measurable_snd, exjLaw_map_snd M l Q⟩
  have hm {f : (ℤ → ShellField d) → ℝ≥0∞} (h : AEMeasurable f M.P.toMeasure) :
      ∫⁻ q, f q.1 ∂μ = ∫⁻ ω, f ω ∂M.P.toMeasure := by
    exact (lintegral_map' (hf.map_eq.symm ▸ h) hf.measurable.aemeasurable).symm.trans
      (congrArg (fun ν ↦ ∫⁻ ω, f ω ∂ν) hf.map_eq)
  have hm' {f : (ℤ → ShellField d) → ℝ≥0∞} (h : AEMeasurable f M.P.toMeasure) :
      ∫⁻ q, f q.2 ∂μ = ∫⁻ ω, f ω ∂M.P.toMeasure := by
    exact (lintegral_map' (hg.map_eq.symm ▸ h) hg.measurable.aemeasurable).symm.trans
      (congrArg (fun ν ↦ ∫⁻ ω, f ω ∂ν) hg.map_eq)
  have H := qiwin_holder_of_exponents (μ := μ) hr hs hα hβ hr₀ hsum
    (fun a ↦ (hG a).comp_quasiMeasurePreserving hf.quasiMeasurePreserving)
    (hZ.comp_quasiMeasurePreserving hf.quasiMeasurePreserving)
    (hZ'.comp_quasiMeasurePreserving hg.quasiMeasurePreserving)
    (hO.comp_quasiMeasurePreserving hg.quasiMeasurePreserving)
    (B := B) (fun a ↦ (hm ((hG a).pow_const (2 / α))).le.trans (hgm a))
    ((hm (hZ.pow_const _)).le.trans hzm) ((hm' (hZ'.pow_const _)).le.trans hzm')
  rw [← hm' (hO.pow_const (s / r₀))]
  exact H

/-- After applying the conditional window bound, the summand indexed by
one annulus is bounded by the oscillation moment on that annulus's enlarged cube.
All moment hypotheses use the original shell law. -/
theorem qiwinB5_copy_moment {d : ℕ} (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {ι : Type*} [Fintype ι] (hr : Fintype.card ι ≤ 2) {s : ℝ} (hs : 0 ≤ s)
    {G : ι → (ℤ → ShellField d) → ℝ≥0∞} {Z Z' O : (ℤ → ShellField d) → ℝ≥0∞}
    (hG : ∀ a, AEMeasurable (G a) M.P.toMeasure) (hZ : AEMeasurable Z M.P.toMeasure)
    (hZ' : AEMeasurable Z' M.P.toMeasure) (hO : AEMeasurable O M.P.toMeasure)
    {B : ℝ≥0∞} (hgm : ∀ a, ∫⁻ ω, G a ω ^ (20 : ℕ) ∂M.P.toMeasure ≤ (3 : ℝ≥0∞) ^ (20 : ℕ))
    (hzm : ∫⁻ ω, Z ω ^ (20 * s) ∂M.P.toMeasure ≤ B ^ (20 * s))
    (hzm' : ∫⁻ ω, Z' ω ^ (20 * s) ∂M.P.toMeasure ≤ B ^ (20 * s)) :
    (∫⁻ q, (∏ a, G a q.1) * (Z q.1 * Z' q.2) ^ (2 * s) * O q.2 ^ s ∂exjLaw M l Q) ≤
      (3 : ℝ≥0∞) ^ Fintype.card ι * B ^ (4 * s) *
        (∫⁻ ω, O ω ^ (10 / 7 * s) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  have H := qiwin_copy_moment_of_exponents M l Q (α := 1 / 10) (β := 1 / 10) (r₀ := 7 / 10) (B := B) hr hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG hZ hZ' hO
  simp only [(qiwin_tenth_exponents s).1, qiwin_tenth_exponents s, ENNReal.rpow_natCast] at H
  exact H hgm hzm hzm'

end QuenchedIntermittency.Moments
