module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.matInner
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Second.Spectrum.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! # The sites of the single-shell tilt

Step D2 of `sections/13-bshells.tex` (lines 175–189): the sites `z` of `D₀ ℤ^d`, their cubes `Q_z`,
neighbourhoods `B_z` and cells `C_z`, the observables `X_z = ∫_{Q_z} A : 𝐣₀`, and the independence
of the values of the shell on separated sets. A site is given by its integer coordinates `z`, so
that its centre is `D₀ z`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ}

/-- The spacing `D₀ = ⌈4√d⌉ + 4` of the sites. -/
@[expose] noncomputable def spacing (d : ℕ) : ℕ := ⌈4 * Real.sqrt d⌉₊ + 4

/-- The centre `D₀ z` of the site `z`. -/
@[expose] noncomputable def site (z : Fin d → ℤ) : Vec d := fun i ↦ (spacing d : ℝ) * z i

/-- The unit cube `Q_z` of a site. -/
@[expose] def siteCube (z : Fin d → ℤ) : Set (Vec d) := cube (site z) 0

/-- The neighbourhood `B_z = {y : dist (y, Q_z) < √d}`. -/
@[expose] def siteBlock (z : Fin d → ℤ) : Set (Vec d) :=
  {y | ∃ q ∈ siteCube z, vecNorm (y - q) < Real.sqrt d}

/-- The cell `C_z = z + [-D₀/2, D₀/2)^d`. -/
@[expose] def siteCell (z : Fin d → ℤ) : Set (Vec d) :=
  {x | ∀ i, site z i - (spacing d : ℝ) / 2 ≤ x i ∧ x i < site z i + (spacing d : ℝ) / 2}

/-- The observable `X_z = ∫_{Q_z} A : 𝐣`. -/
@[expose] noncomputable def siteObs (A : Mat d) (z : Fin d → ℤ) (j : ShellField d) : ℝ :=
  ∫ x in siteCube z, matInner A (j x)

/-- The `σ`-algebra of the values of a shell on `U`. -/
@[reducible, expose] def fieldSigma (U : Set (Vec d)) : MeasurableSpace (ShellField d) :=
  ⨆ y ∈ U, MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance

theorem spacing_ge (d : ℕ) : 4 * Real.sqrt d + 4 ≤ spacing d := by
  unfold spacing
  push_cast
  linarith [Nat.le_ceil (4 * Real.sqrt d)]

theorem mem_siteCube {z : Fin d → ℤ} {x : Vec d} : x ∈ siteCube z ↔ ‖x - site z‖ < 1 / 2 := by
  rw [siteCube, mem_cube_iff_norm_sub_lt, zpow_zero]

theorem measurableSet_siteCube (z : Fin d → ℤ) : MeasurableSet (siteCube z) := measurableSet_cube _ _

theorem norm_sub_site_lt_of_mem_siteBlock {z : Fin d → ℤ} {y : Vec d} (hy : y ∈ siteBlock z) :
    ‖y - site z‖ < 1 / 2 + Real.sqrt d := by
  obtain ⟨q, hq, h⟩ := hy
  have h₁ := (sospec_norm_le_vecNorm (y - q)).trans_lt h
  have h₂ := norm_sub_le_norm_sub_add_norm_sub y q (site z)
  linarith [mem_siteCube.1 hq]

theorem norm_sub_site_le_of_mem_siteCell {z : Fin d → ℤ} {y : Vec d} (hy : y ∈ siteCell z) :
    ‖y - site z‖ ≤ (spacing d : ℝ) / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
  constructor <;> linarith [(hy i).1, (hy i).2]

theorem mem_siteCell_of_norm_sub_lt {z : Fin d → ℤ} {y : Vec d}
    (hy : ‖y - site z‖ < (spacing d : ℝ) / 2) : y ∈ siteCell z := fun i ↦ by
  have h := (norm_le_pi_norm (y - site z) i).trans_lt hy
  rw [Real.norm_eq_abs, abs_lt, Pi.sub_apply] at h
  constructor <;> linarith

/-- The block of a site lies in its cell. -/
theorem siteBlock_subset_siteCell (z : Fin d → ℤ) : siteBlock z ⊆ siteCell z := fun y hy ↦
  mem_siteCell_of_norm_sub_lt (by
    linarith [norm_sub_site_lt_of_mem_siteBlock hy, spacing_ge d, Real.sqrt_nonneg (d : ℝ)])

theorem spacing_le_norm_site_sub {z w : Fin d → ℤ} (h : z ≠ w) :
    (spacing d : ℝ) ≤ ‖site z - site w‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (norm_le_pi_norm (site z - site w) i)
  have h₁ : (1 : ℝ) ≤ |(z i : ℝ) - w i| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  rw [Pi.sub_apply, site, site, ← mul_sub, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h₁

/-- A point near the site `z` is far from the cube of another site. -/
theorem le_vecNorm_sub_of_near {z w : Fin d → ℤ} (h : z ≠ w) {x y : Vec d}
    (hx : ‖x - site z‖ ≤ (spacing d : ℝ) / 2) (hy : y ∈ siteCube w) :
    2 * Real.sqrt d ≤ vecNorm (x - y) := by
  have h₁ := spacing_le_norm_site_sub h
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (site z) x (site w)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub x y (site w)
  rw [norm_sub_rev (site z) x] at h₂
  linarith [mem_siteCube.1 hy, spacing_ge d, sospec_norm_le_vecNorm (x - y)]

/-- Two different sites are not both near the same point. -/
theorem eq_of_near {z w : Fin d → ℤ} {x : Vec d} (hz : ‖x - site z‖ ≤ (spacing d : ℝ) / 2)
    (hw : ‖x - site w‖ < (spacing d : ℝ) / 2) : z = w := by
  by_contra h
  have h₁ := spacing_le_norm_site_sub h
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (site z) x (site w)
  rw [norm_sub_rev (site z) x] at h₂
  linarith

/-- Outside the block of a site the distance to its cube is at least `√d`. -/
theorem le_vecNorm_sub_of_notMem {z : Fin d → ℤ} {x y : Vec d} (hx : x ∉ siteBlock z)
    (hy : y ∈ siteCube z) : Real.sqrt d ≤ vecNorm (x - y) :=
  not_lt.1 fun h ↦ hx ⟨y, hy, h⟩

theorem fieldSigma_le (U : Set (Vec d)) :
    fieldSigma U ≤ (inferInstance : MeasurableSpace (ShellField d)) :=
  iSup₂_le fun y _ ↦ (ShellField.measurable_eval y).comap_le

theorem fieldSigma_mono {U V : Set (Vec d)} (h : U ⊆ V) : fieldSigma U ≤ fieldSigma V :=
  biSup_mono fun _ hy ↦ h hy

theorem measurable_eval_fieldSigma {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U) (a b : Fin d) :
    Measurable[fieldSigma U] fun j : ShellField d ↦ j x a b := by
  have h : Measurable[fieldSigma U] fun j : ShellField d ↦ j x :=
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun y (_ : y ∈ U) ↦
      MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance) x hx)
  exact ((measurable_pi_apply b).comp (measurable_pi_apply a)).comp h

/-- The values of the shell on two sets at distance `√d` are independent. -/
theorem indep_fieldSigma {M : ABKModel d} (hs : PointRangeDependence M) {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d ≤ vecNorm (x - y)) :
    Indep (fieldSigma U) (fieldSigma V) (ShellField.zeroShellLaw M.P).toMeasure := by
  have hp : Measurable fun ω : ℤ → ShellField d ↦ ω 0 := measurable_pi_apply 0
  have hc (S : Set (Vec d)) : (fieldSigma S).comap (fun ω : ℤ → ShellField d ↦ ω 0) =
      ⨆ x ∈ S, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance := by
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have hind := hs U V hU hV h
  rw [← hc, ← hc, Indep_iff] at hind
  rw [Indep_iff]
  intro E F hE hF
  have hE' := fieldSigma_le U _ hE
  have hF' := fieldSigma_le V _ hF
  change M.P.toMeasure.map (fun ω ↦ ω 0) (E ∩ F) =
    M.P.toMeasure.map (fun ω ↦ ω 0) E * M.P.toMeasure.map (fun ω ↦ ω 0) F
  rw [Measure.map_apply hp (hE'.inter hF'), Measure.map_apply hp hE', Measure.map_apply hp hF']
  exact hind _ _ ⟨E, hE, rfl⟩ ⟨F, hF, rfl⟩

theorem continuous_matInner_shell (A : Mat d) (j : ShellField d) :
    Continuous fun x ↦ matInner A (j x) := by
  simp only [FirstOrder.dec_matInner_eq]
  have h (a b : Fin d) : Continuous fun x ↦ j x a b :=
    (ShellField.contDiff_two j).continuous.matrix_elem a b
  fun_prop

/-- The observable of a site depends only on the values of the shell on its cube. -/
theorem measurable_siteObs_fieldSigma (A : Mat d) (z : Fin d → ℤ) :
    Measurable[fieldSigma (siteCube z)] (siteObs A z) := by
  let _ : MeasurableSpace (ShellField d) := fieldSigma (siteCube z)
  have h : Measurable (Function.uncurry
      fun (x : siteCube z) (j : ShellField d) ↦ matInner A (j x)) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (fun j ↦ (continuous_matInner_shell A j).comp continuous_subtype_val) fun x ↦ ?_
    simp only [FirstOrder.dec_matInner_eq]
    exact Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
      (measurable_eval_fieldSigma x.2 a b).const_mul _
  have : IsFiniteMeasure (Measure.comap (Subtype.val : siteCube z → Vec d) volume) := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe (measurableSet_siteCube z)).comap_apply, Set.image_univ,
      Subtype.range_coe]
    exact volume_cube_lt_top _ _
  have hm := (h.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := Measure.comap Subtype.val volume)
  have e : siteObs A z = fun j ↦ ∫ x : siteCube z, matInner A (j x)
      ∂Measure.comap Subtype.val volume := by
    funext j
    exact (integral_subtype_comap (measurableSet_siteCube z) fun x ↦ matInner A (j x)).symm
  rw [e]
  exact hm.measurable

theorem measurable_siteObs (A : Mat d) (z : Fin d → ℤ) : Measurable (siteObs A z) :=
  (measurable_siteObs_fieldSigma A z).mono (fieldSigma_le _) le_rfl

end QuenchedIntermittency.ShellTilt
