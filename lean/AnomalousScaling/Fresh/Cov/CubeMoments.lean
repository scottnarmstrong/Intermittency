module

public import AnomalousScaling.Fresh.Cov.Moments
public import AnomalousScaling.Model.Core.Cells
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Fresh.Shell.Displays
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second moments on the Dirichlet cube

Joint measurability and uniform second-moment bounds justify exchanging the spatial average
and the expectation in the proof of AZ, Lemma 6.2.
-/

public section

open MeasureTheory Homogenization Book.Ch02 TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

variable {d : ℕ} [NeZero d]

theorem measurable_uncurry_of_continuousOn {X Ω : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    {U : Set X} (hU : MeasurableSet U) {f : X → Ω → ℝ}
    (hc : ∀ ω, ContinuousOn (fun x ↦ f x ω) U)
    (hm : ∀ x ∈ U, Measurable (f x))
    (hz : ∀ x ∉ U, ∀ ω, f x ω = 0) :
    Measurable (Function.uncurry f) := by
  let S : Set (X × Ω) := Prod.fst ⁻¹' U
  have hS : MeasurableSet S := measurable_fst hU
  have h : Measurable (fun p : U × Ω ↦ f p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (x : U) ω ↦ f x ω) (fun ω ↦ (hc ω).domRestrict) (fun x ↦ hm x x.2)
  let t (p : S) : U × Ω := (⟨p.1.1, p.2⟩, p.1.2)
  have ht : Measurable t :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  have he : (fun p : (Sᶜ : Set (X × Ω)) ↦ f p.1.1 p.1.2) = fun _ ↦ 0 :=
    funext fun p ↦ hz p.1.1 p.2 p.1.2
  refine measurable_of_restrict_of_restrict_compl hS (h.comp ht) ?_
  change Measurable (fun p : (Sᶜ : Set (X × Ω)) ↦ f p.1.1 p.1.2)
  rw [he]
  exact measurable_const

theorem measurable_uncurry_oneShellMatrix_apply {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (i j : Fin d) :
    Measurable fun p : Vec d × ShellField d ↦ oneShellMatrix hU p.2 p.1 i j := by
  apply measurable_uncurry_of_continuousOn hU.1.measurableSet
    (f := fun x j' ↦ oneShellMatrix hU j' x i j)
  · exact fun j' ↦ continuousOn_oneShellMatrix_apply hU j' i j
  · exact fun _ hx ↦ measurable_oneShellMatrix hU hx i j
  · intro x hx j'
    have hz : oneShellMatrix hU j' x = 0 :=
      (Classical.choose_spec (existsUnique_oneShellMatrix hU j')).1.1 x hx
    exact congrFun (congrFun hz i) j

theorem integral_sq_le_of_lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    (∫ ω, f ω ^ 2 ∂μ) ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hf.pow_const 2).aestronglyMeasurable, ← ENNReal.toReal_ofReal hB0]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB

omit [NeZero d] in
/-- A sub-Gaussian bound on the operator norm bounds the second moment of any measurable entry. -/
theorem _root_.AnomalousScaling.memLp_entry_and_integral_sq_le_of_psi2Norm_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat d} (i j : Fin d)
    (hA : Measurable fun ω ↦ A ω i j) {C : ℝ} (hC : 0 ≤ C)
    (hψ : psi2Norm (fun ω ↦ matrixOperatorNorm (A ω)) μ ≤ ENNReal.ofReal C) :
    MemLp (fun ω ↦ A ω i j) 2 μ ∧ (∫ ω, A ω i j ^ 2 ∂μ) ≤ (2 * Real.sqrt 2 * C) ^ 2 := by
  have h := (eLpNorm'_le_psi2Norm (μ := μ) (q := 2)
    (X := fun ω ↦ matrixOperatorNorm (A ω)) one_le_two).trans (mul_le_mul_right hψ _)
  have hint : ∫⁻ ω, ENNReal.ofReal (A ω i j ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * C) ^ 2) := by
    refine (lintegral_oneShellEntry_sq_le μ A i j).trans ?_
    calc
      (∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ 2) ∂μ) =
          ∫⁻ ω, ‖matrixOperatorNorm (A ω)‖ₑ ^ (2 : ℝ) ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.enorm_of_nonneg (matrixOperatorNorm_nonneg _),
          ENNReal.rpow_two, ENNReal.ofReal_pow (matrixOperatorNorm_nonneg _)]
      _ ≤ _ := by
        rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' two_pos, ENNReal.rpow_two,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
        exact pow_le_pow_left' h 2
  exact ⟨memLp_two_of_lintegral_sq_le hA hint, integral_sq_le_of_lintegral_sq_le hA (sq_nonneg _) hint⟩

theorem exists_oneShellCube_entry_sq_bound (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (l : ℤ) (x : Vec d), x ∈ cube (0 : Vec d) l → ∀ i j : Fin d,
        let f := fun ω : ℤ → ShellField d ↦ oneShellMatrix
          (cube_isDomain (0 : Vec d) l) (ω 0) x i j
        MemLp f 2 M.P.toMeasure ∧ (∫ ω, f ω ^ 2 ∂M.P.toMeasure) ≤ B := by
  obtain ⟨C, hC, hpt⟩ := exists_psi2Norm_oneShellMatrix_le d
  refine ⟨(2 * Real.sqrt 2 * C) ^ 2, by positivity, fun M γ cstar hM l x hx i j ↦ ?_⟩
  let A (ω : ℤ → ShellField d) := oneShellMatrix (cube_isDomain (0 : Vec d) l) (ω 0) x
  have hψ := hpt M γ cstar hM 0 l 0 x hx
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hψ
  have hm := (measurable_oneShellMatrix (cube_isDomain (0 : Vec d) l) hx i j).comp
    (ShellField.measurable_shellCoordinate 0)
  exact memLp_entry_and_integral_sq_le_of_psi2Norm_le (A := A) i j hm hC.le hψ

theorem abs_integral_mul_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {B : ℝ} (hfB : (∫ ω, f ω ^ 2 ∂μ) ≤ B) (hgB : (∫ ω, g ω ^ 2 ∂μ) ≤ B) :
    (∫ ω, ‖f ω * g ω‖ ∂μ) ≤ B := by
  have hi (h : Ω → ℝ) (hh : MemLp h 2 μ) : Integrable (fun ω ↦ h ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
  calc
    (∫ ω, ‖f ω * g ω‖ ∂μ) ≤ ∫ ω, ((f ω ^ 2 + g ω ^ 2) / 2) ∂μ := by
      refine integral_mono (hf.integrable_mul hg).norm
        (((hi f hf).add (hi g hg)).div_const _) fun ω ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith only [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    _ ≤ B := by
      rw [integral_div, integral_add (hi f hf) (hi g hg)]
      linarith only [hfB, hgB]

theorem integrable_uncurry_mul_of_uniform_sq {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {ν : Measure X} {μ : Measure Ω}
    [IsFiniteMeasure ν] [SFinite μ] {f g : X → Ω → ℝ}
    (hmf : Measurable (Function.uncurry f)) (hmg : Measurable (Function.uncurry g))
    (B : ℝ) (hb : ∀ᵐ x ∂ν, (MemLp (f x) 2 μ ∧ (∫ ω, f x ω ^ 2 ∂μ) ≤ B) ∧
      (MemLp (g x) 2 μ ∧ (∫ ω, g x ω ^ 2 ∂μ) ≤ B)) :
    Integrable (fun p : X × Ω ↦ f p.1 p.2 * g p.1 p.2) (ν.prod μ) := by
  let F (p : X × Ω) := f p.1 p.2 * g p.1 p.2
  have hm : Measurable F := hmf.mul hmg
  show Integrable F (ν.prod μ)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hb] with x hx
    exact hx.1.1.integrable_mul hx.2.1
  · refine (integrable_const B).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact abs_integral_mul_le_of_sq_le hx.1.1 hx.2.1 hx.1.2 hx.2.2

theorem measurable_uncurry_oneShellMatrix_coordinate (l : ℤ) (i j : Fin d) :
    Measurable (fun p : Vec d × (ℤ → ShellField d) ↦
      oneShellMatrix (cube_isDomain (0 : Vec d) l) (p.2 0) p.1 i j) := by
  let T (p : Vec d × (ℤ → ShellField d)) : Vec d × ShellField d := (p.1, p.2 0)
  have hT : Measurable T :=
    measurable_fst.prodMk ((ShellField.measurable_shellCoordinate 0).comp measurable_snd)
  have h := (measurable_uncurry_oneShellMatrix_apply (cube_isDomain (0 : Vec d) l) i j).comp hT
  simpa only [Function.comp_def, T] using h

theorem integrable_uncurry_oneShellMatrix_mul (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (l : ℤ) (a b c e : Fin d) :
    let U := cube (0 : Vec d) l
    let A := fun x (ω : ℤ → ShellField d) ↦ oneShellMatrix (cube_isDomain (0 : Vec d) l) (ω 0) x
    Integrable (fun p : Vec d × (ℤ → ShellField d) ↦ A p.1 p.2 a b * A p.1 p.2 c e)
      ((volume.restrict U).prod M.P.toMeasure) := by
  intro U A
  have hU := cube_isDomain (0 : Vec d) l
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict U) := hfin
  obtain ⟨B, _, hbound⟩ := exists_oneShellCube_entry_sq_bound d
  have hm (i j : Fin d) :
      Measurable (Function.uncurry (fun x ω ↦ A x ω i j)) :=
    measurable_uncurry_oneShellMatrix_coordinate l i j
  refine integrable_uncurry_mul_of_uniform_sq (ν := volume.restrict U) (μ := M.P.toMeasure)
    (f := fun x ω ↦ A x ω a b) (g := fun x ω ↦ A x ω c e) (hm a b) (hm c e) B ?_
  filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
  exact ⟨hbound M γ cstar hM l x hx a b, hbound M γ cstar hM l x hx c e⟩

end AnomalousScaling.Fresh
