module

public import AZCondensed.Frozen.Defs.PointRangeDependence
public import Mathlib.MeasureTheory.Function.L2Space
import AZCondensed.Fresh.Sums.Decorrelation
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # Vanishing matrix square from shell decorrelation -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Covariance

/-- Stationarity shifts the spatial offset in a shell correlation from
the second factor to the first, reversing its sign. -/
theorem integral_shell_correlation_reverse {d : ℕ} (M : ABKModel d)
    (f g : ShellField d → ℝ) (hf : Measurable f) (hg : Measurable g) (x : Vec d) :
    (∫ ω : ℤ → ShellField d, f (ω 0) * g (ShellField.translateSequence x ω 0) ∂M.P.toMeasure) =
      ∫ ω : ℤ → ShellField d, f (ShellField.translateSequence (-x) ω 0) * g (ω 0) ∂M.P.toMeasure := by
  let μ := M.P.toMeasure
  let T := ShellField.translateSequence x
  let B (ω : ℤ → ShellField d) := f (ShellField.translateSequence (-x) ω 0) * g (ω 0)
  have mp : MeasurePreserving T μ μ :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  have hb : Measurable B :=
    ((hf.comp (ShellField.measurable_shellCoordinate 0)).comp
      (ShellField.measurable_translateSequence (-x))).mul (hg.comp (ShellField.measurable_shellCoordinate 0))
  have hm : AEStronglyMeasurable B (μ.map T) := hb.stronglyMeasurable.aestronglyMeasurable
  have hmap := integral_map mp.measurable.aemeasurable hm
  rw [mp.map_eq] at hmap
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hmap.symm
  have he : ShellField.translateSequence (-x) (T ω) 0 = ω 0 := by
    apply ShellField.ext
    intro y
    simp [T, ShellField.translateSequence_apply, add_assoc]
  change _ = f (ShellField.translateSequence (-x) (T ω) 0) * g (T ω 0)
  rw [he]

/-- A centred zero-shell matrix observable with constant matrix correlation
has zero expected matrix square, entry by entry. -/
theorem integral_shell_matrix_square_eq_zero_of_constant
    {d : ℕ} (M : ABKModel d) (hrange : PointRangeDependence M)
    (F : ShellField d → Mat d)
    (h₂ : ∀ i j, MemLp (fun ω : ℤ → ShellField d ↦ F (ω 0) i j) 2 M.P.toMeasure)
    (hm : ∀ i j, AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ F (ω 0) i j) M.P.toMeasure)
    (h₀ : ∀ i j, (∫ ω : ℤ → ShellField d, F (ω 0) i j ∂M.P.toMeasure) = 0)
    (hconst : ∀ (x : Vec d) (i j : Fin d),
      (∫ ω : ℤ → ShellField d, (F (ω 0) * F (ShellField.translateSequence x ω 0)) i j
        ∂M.P.toMeasure) =
      ∫ ω : ℤ → ShellField d, (F (ω 0) * F (ω 0)) i j ∂M.P.toMeasure)
    (i j : Fin d) :
    (∫ ω : ℤ → ShellField d, (F (ω 0) * F (ω 0)) i j ∂M.P.toMeasure) = 0 := by
  let μ := M.P.toMeasure
  let H (x : Vec d) := ∫ ω : ℤ → ShellField d,
    (F (ω 0) * F (ShellField.translateSequence x ω 0)) i j ∂μ
  have he (x : Vec d) : H x =
      ∑ a, ∫ ω : ℤ → ShellField d, F (ω 0) i a * F (ShellField.translateSequence x ω 0) a j ∂μ := by
    have mp : MeasurePreserving (ShellField.translateSequence x) μ μ :=
      ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
    simp only [H, Matrix.mul_apply]
    exact integral_finsetSum _ fun a _ ↦
      (h₂ i a).integrable_mul ((h₂ a j).comp_measurePreserving mp)
  have ht (a : Fin d) : Tendsto (fun x : Vec d ↦
      ∫ ω : ℤ → ShellField d, F (ω 0) i a * F (ShellField.translateSequence x ω 0) a j ∂μ)
      (Bornology.cobounded (Vec d)) (𝓝 0) :=
    Sums.tendsto_integral_mul_translate_zero M hrange (fun s ↦ F s i a) (fun s ↦ F s a j)
      (h₂ i a) (h₂ a j) (hm i a) (hm a j) (h₀ i a) (h₀ a j)
  have hlim : Tendsto H (Bornology.cobounded (Vec d)) (𝓝 0) := by
    rw [funext he]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ ↦ ht a)
  have hdim := M.shellPrefix.dimension
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let : NeBot (Bornology.cobounded (Vec d)) := NormedSpace.cobounded_neBot ℝ (Vec d)
  have hc : Tendsto H (Bornology.cobounded (Vec d))
      (𝓝 (∫ ω : ℤ → ShellField d, (F (ω 0) * F (ω 0)) i j ∂μ)) := by
    have hH : H = fun _ ↦ ∫ ω : ℤ → ShellField d, (F (ω 0) * F (ω 0)) i j ∂μ :=
      funext fun x ↦ hconst x i j
    rw [hH]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hc hlim

end AZCondensed.Fresh.Covariance
