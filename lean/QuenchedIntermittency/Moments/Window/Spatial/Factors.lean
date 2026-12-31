module

public import QuenchedIntermittency.Moments.Window.Spatial.Det
import QuenchedIntermittency.Moments.Window.Spatial.Integrands
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import AnomalousScaling.Weighted.Children.TreeChild
public import QuenchedIntermittency.Frozen.Defs.Moments_cubeOscAvg
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg

/-!
# The factors in the integrated replacement estimate

These definitions name the cell average, the window factor, the two errors,
and the enlarged-cube oscillation in Proposition 5.4(b).
-/

@[expose] public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

/-- The window factor (F_w) in (e.mom.det). -/
noncomputable abbrev qiwinB7_factor (M : ABKModel d) (Cδ : ℝ) (n m : ℤ) (p : ℝ)
    (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ p *
    ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω

/-- The annular error (Z_b) in (e.mom.det). -/
noncomputable abbrev qiwinB7_innerError (M : ABKModel d) (i m : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (qiresampleZ M (i - 2) m
    (fun j : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx j)) ω)

/-- The copied singleton error (Z'_b) in (e.mom.det). -/
noncomputable abbrev qiwinB7_outerError (M : ABKModel d) (i m : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (qiresampleZ M (i + 4) m (fun _ : Fin 1 ↦ x) ω)

/-- The window factor with the error at the order `t` and the maximal observables at the order `p`. -/
noncomputable abbrev qiwin_factor_of_orders (M : ABKModel d) (Cδ : ℝ) (n m : ℤ) (t p : ℝ)
    (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ t *
    ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω

/-- The window factor with two orders is Borel measurable on the shell space. -/
theorem qiwin_measurable_factor_of_orders (M : ABKModel d) (Cδ : ℝ) {n m : ℤ} {t p : ℝ}
    (hp : 0 ≤ p) (w : Window d) (hn : n + 2 ≤ w.scale) :
    Measurable (qiwin_factor_of_orders M Cδ n m t p w) :=
  ((qiwinB5_borel_error M w.scale m (fun _ : Fin 1 ↦ w.centre)).ennreal_ofReal.pow_const t).mul
    (Finset.measurable_sum _ fun j _ ↦ wtChildren_measurable_flatObservable M Cδ (Pi.single j 1) m hn hp)

/-- The window factor is Borel measurable on the shell space. -/
theorem qiwinB7_measurable_factor (M : ABKModel d) (Cδ : ℝ) {n m : ℤ} {p : ℝ}
    (hp : 0 ≤ p) (w : Window d) (hn : n + 2 ≤ w.scale) :
    Measurable (qiwinB7_factor M Cδ n m p w) :=
  qiwin_measurable_factor_of_orders M Cδ hp w hn

/-- `cubeOscAvg` at the index `l - 4` is the oscillation on the cube of scale `l`. -/
theorem cubeOscAvg_sub_four (M : ABKModel d) (l m : ℤ) (x ξ : Vec d)
    (hU : cube x (l - 4 + 4) ⊆ cube 0 m) (ω : ℤ → ShellField d) :
    cubeOscAvg M (l - 4) m x ξ hU ω = ENNReal.ofReal (cubeOscillation (cube x l) l
      (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) := by
  unfold cubeOscAvg
  rw [sub_add_cancel]

end QuenchedIntermittency.Moments
