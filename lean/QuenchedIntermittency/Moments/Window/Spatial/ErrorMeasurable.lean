module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Weighted.Defs.Bad
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.Count.PathLaw

/-!
# Measurability of the replacement error

The centring cube in the annular replacement error is the first cube of the family.
The error on every other cube is computed with the same centring matrix.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted

namespace QuenchedIntermittency.Moments

/-- The window or annular replacement error is measurable for any σ-algebra
that makes the coefficients on its error and centring cubes measurable. -/
theorem qiwinB5_measurable_error {d : ℕ} [NeZero d] (M : ABKModel d) (i m : ℤ)
    {N : ℕ} (x : Fin (N + 1) → Vec d) (g : MeasurableSpace (ℤ → ShellField d))
    (hm : ∀ j, ∀ y ∈ closure (rotCube 1 (x j) i), ∀ a b,
      Measurable[g] fun ω ↦ coeffField M.nu m ω y a b)
    (hi : ∀ y ∈ closure (rotCube 1 (x 0) i), ∀ a b,
      Measurable[g] fun ω ↦ coeffField M.nu i ω y a b) :
    Measurable[g] (qiresampleZ M i m x) := by
  let : MeasurableSpace (ℤ → ShellField d) := g
  have he (ω : ℤ → ShellField d) :
      shellBand ω i m = fun y ↦ coeffField M.nu m ω y - coeffField M.nu i ω y := by
    funext y
    rw [coeffField_eq_add_shellBand M.nu ω i m y]
    abel
  have hh (j : Fin (N + 1)) := measurable_homogErrorS_centered (mΩ := g) M.nu_pos
    (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (x j) i m i
    (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (x 0) i
    (by norm_num : (0 : ℝ) < 1 / 32) (Annealed.sigmaBar M i).2 (hm j) (hm 0) hi
  unfold qiresampleZ
  refine measurable_const.add (Measurable.iSup fun j ↦ ?_)
  simpa only [he] using hh j

/-- The same error is Borel measurable on the shell sequence space, which is
the carrier of each marginal of the resampling law. -/
theorem qiwinB5_borel_error {d : ℕ} [NeZero d] (M : ABKModel d) (i m : ℤ)
    {N : ℕ} (x : Fin (N + 1) → Vec d) : Measurable (qiresampleZ M i m x) :=
  qiwinB5_measurable_error M i m x _ (fun _ y _ a b ↦ count_measurable_coeffEntry M.nu m y a b)
    (fun y _ a b ↦ count_measurable_coeffEntry M.nu i y a b)

end QuenchedIntermittency.Moments
