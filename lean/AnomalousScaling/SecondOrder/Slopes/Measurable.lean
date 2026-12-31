module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.TwoLevel.Window.Objects
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.LocalStability.Meas.Mean
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Weighted.Basic.Homogeneity

/-!
# Measurability of the objects of the coarse-slope lemma

The norm of the coarse slope is measurable for the completed σ-algebra; the cell moment `𝖰_V`
and the maximal observable `S*_V` of a window of scale `l` are measurable for `𝓕_{≤l}`, and
`S*_V > 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

/-- The norm of the coarse slope of the configuration in an unrotated window is measurable for
the completed σ-algebra. -/
theorem so_measurable_windowSlope (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (x : Vec d) :
    Measurable[completedSigma M] fun ω ↦
      matrixOperatorNorm (windowSlope M hs 1 x i ω) := by
  have h₁ := (AnomalousScaling.subcube_subset_cube (d := d) le_rfl hs.2.1 i.2.2).2.1
  have h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m := by
    have h := (AnomalousScaling.subcube_subset_cube (d := d) (x := 0) le_rfl hs.2.2
      (v := i.1.1) (by rw [sub_zero]; exact i.2.1)).2.1
    rwa [latticePt_zero] at h
  have hint := (AnomalousScaling.LocalStability.loc_meas (σbar := fun _ ↦ (1 : ℝ)) M hM hs i
    ⟨1, one_pos, fun _ ↦ le_rfl⟩ ⟨1, fun _ _ ↦ le_rfl⟩ h₁ h₂).1
  have hsm := ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable
    hint.aestronglyMeasurable
  have h0 : Measurable[completedSigma M] fun ω ↦ matrixOperatorNorm (coarseSlope M hs i ω) :=
    NullMeasurable.congr (μ := M.P.toMeasure) hsm.stronglyMeasurable_mk.measurable
      (ae_iff.2 (ae_iff.1 hsm.ae_eq_mk.symm))
  have h : (fun ω ↦ matrixOperatorNorm (windowSlope M hs 1 x i ω)) =
      fun ω ↦ matrixOperatorNorm (coarseSlope M hs i (envPull 1 x ω)) := funext fun ω ↦ by
    have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    rw [windowSlope, h1, Matrix.one_mul, Matrix.mul_one]
  rw [h]
  have hmp := so_measurePreserving_completed M hrot x
  have hm : @Measurable _ _ (completedSigma M) (completedSigma M) (envPull (d := d) 1 x) :=
    @MeasurePreserving.measurable _ _ (completedSigma M) (completedSigma M) _ _ _ hmp
  exact @Measurable.comp _ _ _ (completedSigma M) (completedSigma M) _ _ _ h0 hm

/-- `𝖰_V` is measurable for `𝓕_{≤l}`, `l` the scale of the window. -/
theorem so_measurable_cellMoment (M : ABKModel d) {n l : ℤ} (hl : n + 2 ≤ l)
    (z : Fin d → ℤ) (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    Measurable[sigmaLE M l Set.univ]
      fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω) :=
  (measurable_windowCellMatrixMoment (mΩ := sigmaLE M l Set.univ) M.nu_pos hl z e' hp
    fun x _ i j ↦ measurable_coeffField_entry_sigmaLE M M.nu l (Set.mem_univ x) i j).ennreal_ofReal

/-- `S*_V(a_l)` is measurable for `𝓕_{≤l}`. -/
theorem so_measurable_maximal (M : ABKModel d) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} (e' : Vec d)
    {p : ℝ} (hp : 0 ≤ p) {V : Window d} (hn : n + 2 ≤ V.scale) :
    Measurable[sigmaLE M V.scale Set.univ]
      fun ω ↦ maximalObservable σbar Cδ n e' p V (coeffField M.nu V.scale ω) :=
  @measurable_maximalObservable d _ _ (sigmaLE M V.scale Set.univ) M.nu M.nu_pos σbar Cδ n e' p
    V hn hp (fun ω ↦ coeffField M.nu V.scale ω)
    (fun ω i j ↦ (continuous_coeffField M.nu V.scale ω).matrix_elem i j)
    (fun ω x i j ↦ coeffField_add_swap M.nu V.scale ω x i j)
    (fun x _ i j ↦ measurable_coeffField_entry_sigmaLE M M.nu V.scale (Set.mem_univ x) i j)

/-- `S*_V(a_l) > 0`. -/
theorem so_maximal_pos (M : ABKModel d) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} {e' : Vec d}
    (he' : vecNorm e' = 1) {p : ℝ} (hp : 0 < p) {V : Window d} (hn : n + 2 ≤ V.scale)
    (ω : ℤ → ShellField d) :
    0 < maximalObservable σbar Cδ n e' p V (coeffField M.nu V.scale ω) := by
  refine maximalObservable_pos σbar Cδ (fun h ↦ ?_) hp hn
    (AnomalousScaling.coeffField_isUniformlyElliptic M.nu_pos V.scale ω (isDomain_window V).2.1)
  rw [h] at he'
  exact zero_ne_one ((norm_zero (E := EuclideanSpace ℝ (Fin d))).symm.trans he')

end AnomalousScaling.SecondOrder
