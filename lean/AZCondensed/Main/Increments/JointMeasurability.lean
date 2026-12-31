module

public import AZCondensed.Frozen.Defs.incrementStructure
public import AZCondensed.Main.Increments.RotationLaw
public import AZCondensed.Main.Increments.GridAverage
public import AZCondensed.Main.Increments.PointValues
import AZCondensed.Growth.Basic.IncrementScales
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Series.ShellSeries
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Joint measurability and spatial pullback for increments

Adapted from `AnomalousScaling/Ext/Increment/Vectors.lean`. The canonical interior representative
lets the slope depend on the rotation.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Increments

noncomputable section

variable {d : ℕ}

theorem increment_endpoints {m : ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) {e' : Vec d} (he' : vecNorm e' = 1)
    {x : Vec d} (hx : x ∈ cube (0 : Vec d) (m - 2)) :
    x ∈ cube (0 : Vec d) m ∧ x + r • e' ∈ cube (0 : Vec d) m := by
  have hscale : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
    rw [show m = 2 + (m - 2) by omega, zpow_add₀ (by norm_num)]
    norm_num
  have hr' := hrm.trans (zpow_le_zpow_right₀ (by norm_num) (show m - 5 ≤ m - 2 by omega))
  have hs : 0 < (3 : ℝ) ^ (m - 2) := by positivity
  simp only [Prelim.mem_cube_iff_coord, Pi.zero_apply, sub_zero] at hx ⊢
  constructor
  · intro i
    rw [hscale]
    linarith only [hx i, hs]
  · intro i
    have hi : |e' i| ≤ 1 := by
      have hb : (e' i) ^ 2 ≤ vecNorm e' ^ 2 := by
        rw [vecNorm_sq_eq_vecNormSq]
        exact sq_apply_le_vecNormSq e' i
      have hs := Real.sqrt_le_sqrt hb
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (vecNorm_nonneg _), he'] at hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hscale]
    have hb : |r * e' i| ≤ r := by
      rw [abs_mul, abs_of_nonneg hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hr
    exact (abs_add_le _ _).trans_lt (by linarith only [hx i, hb, hr', hs])

private theorem measurable_increment_cutoff (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    have heq : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
        Cutoff.coefficientCutoff ν m := funext fun ω ↦ dite_eq_left ω.2
    rw [heq]
    exact Cutoff.measurable_coefficientCutoff ν m
  · have heq : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField ν m) =
        fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) :=
      funext fun ω ↦ dite_eq_right ω.2
    rw [heq]
    exact measurable_const

private theorem measurable_increment_continuous_coeff {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → CoeffField d) (hc : ∀ ω, Continuous (a ω))
    (hm : ∀ x i j, Measurable (fun ω ↦ a ω x i j)) :
    Measurable (fun t : Ω × Vec d ↦ a t.1 t.2) := by
  have h (i j : Fin d) : Measurable (fun t : Vec d × Ω ↦ a t.2 t.1 i j) := by
    exact measurable_uncurry_of_continuous_of_measurable (u := fun x ω ↦ a ω x i j)
      (fun ω ↦ (hc ω).matrix_elem i j) (fun x ↦ hm x i j)
  exact measurable_matrix_of_entries (fun i j ↦ (h i j).comp measurable_swap)

theorem measurable_increment_coeff (M : ABKModel d) (m : ℤ) :
    Measurable (fun t : (ℤ → ShellField d) × Vec d ↦ coeffField M.nu m t.1 t.2) := by
  let a (ω : ℤ → ShellField d) : CoeffField d := coeffField M.nu m ω
  have ha : Measurable (coeffField (d := d) M.nu m) := measurable_increment_cutoff M.nu m
  have hc (ω : ℤ → ShellField d) : Continuous (a ω) := ((Model.shell_series_ae M).2 ω m).1
  have hm (x : Vec d) (i j : Fin d) : Measurable (fun ω ↦ a ω x i j) :=
    (measurable_apply_entry x i j).comp ha
  exact measurable_increment_continuous_coeff a hc hm

private theorem measurable_increment_rotated_coeff (M : ABKModel d) (hI : IsRotationInvariant M)
    (m : ℤ) (x : Vec d) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      coeffField M.nu m (rotateEnvironment t.2.1 t.1) x) := by
  rw [show (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      coeffField M.nu m (rotateEnvironment t.2.1 t.1) x) =
      (fun t ↦ matTranspose t.2.1 * coeffField M.nu m t.1 (matVecMul t.2.1 x) * t.2.1) from
    funext fun t ↦ (congrFun (coeffField_rotation M hI t.2 m t.1) x).symm.trans
      (by rw [DirichletMap.rigidPull, add_zero])]
  have hR : Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦ t.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  have hmx : Continuous (fun R : Mat d ↦ matVecMul R x) :=
    continuous_id.matrix_mulVec continuous_const
  have hx := hmx.measurable.comp hR
  have hA := (measurable_increment_coeff M m).comp (measurable_fst.prodMk hx)
  have he (i j : Fin d) : Measurable (fun t : (ℤ → ShellField d) ×
      Matrix.orthogonalGroup (Fin d) ℝ ↦ t.2.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR)
  have ha (i j : Fin d) : Measurable (fun t : (ℤ → ShellField d) ×
      Matrix.orthogonalGroup (Fin d) ℝ ↦ coeffField M.nu m t.1 (matVecMul t.2.1 x) i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  refine measurable_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply, matTranspose]
  exact Finset.measurable_sum _ fun k _ ↦
    (Finset.measurable_sum _ fun l _ ↦ (he l i).mul (ha l k)).mul (he k j)

/-- The canonical point increment admits a jointly measurable extension from the inner cube. -/
theorem exists_measurable_increment_extension {Ω : Type*} [MeasurableSpace Ω]
    (M : ABKModel d) (m : ℤ) (W : Ω → ℤ → ShellField d) (ξ : Ω → Vec d)
    (hξ : Measurable ξ)
    (hW : ∀ x : Vec d, Measurable fun ω ↦ coeffField M.nu m (W ω) x)
    (e' : Vec d) (he' : vecNorm e' = 1) (r : ℝ) (hr : 0 ≤ r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) (p : ℝ) :
    ∃ F : Ω × Vec d → ℝ≥0∞, Measurable F ∧
      ∀ ω x, x ∈ cube (0 : Vec d) (m - 2) →
        let u := shrinkingAverageLimit (harmonicCubeFun M 0 m (W ω) (ξ ω))
        F (ω, x) = ENNReal.ofReal (|u (x + r • e') - u x| ^ p) := by
  let S := cube (0 : Vec d) (m - 2)
  let U := cube (0 : Vec d) m
  let f (t : Ω × U) := shrinkingAverageLimit (harmonicCubeFun M 0 m (W t.1) (ξ t.1)) t.2.1
  have hf : Measurable f := measurable_harmonicCubeFun_representative M m W ξ hξ hW
  let t₀ (x : S) : U := ⟨x.1, (increment_endpoints hr hrm he' x.2).1⟩
  let t₁ (x : S) : U := ⟨x.1 + r • e', (increment_endpoints hr hrm he' x.2).2⟩
  have ht₀ : Measurable t₀ := measurable_subtype_coe.subtype_mk
  have ht₁ : Measurable t₁ := (measurable_subtype_coe.add_const _).subtype_mk
  let H (t : Ω × S) := ENNReal.ofReal (|f (t.1, t₁ t.2) - f (t.1, t₀ t.2)| ^ p)
  have hH : Measurable H := ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp
      ((hf.comp (measurable_id.prodMap ht₁)).sub (hf.comp (measurable_id.prodMap ht₀)))).pow_const p)
  let j : Ω × S → Ω × Vec d := Prod.map id Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtype_coe (Model.cube_isDomain (0 : Vec d) (m - 2)).1.measurableSet)
  obtain ⟨F, hF, heq⟩ := hj.exists_measurable_extend hH (fun _ ↦ inferInstance)
  exact ⟨F, hF, fun ω x hx ↦ congrFun heq (ω, ⟨x, hx⟩)⟩

/-- Pullback of the spatial average to the canonical unrotated representative. -/
theorem increment_laverage_pullback (M : ABKModel d) (hI : IsRotationInvariant M)
    (m : ℤ) (e e' : Vec d) (he' : vecNorm e' = 1) (r : ℝ) (hr : 0 ≤ r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) (p : ℝ) (ω : ℤ → ShellField d)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    haveI := neZero_of_model M
    let u := solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0
    let v := shrinkingAverageLimit
      (harmonicCubeFun M 0 m (rotateEnvironment R.1 ω) (matVecMul (matTranspose R.1) e))
    (⨍⁻ x in rotCube R.1 0 (m - 2), ENNReal.ofReal (|u (x + r • matVecMul R.1 e') - u x| ^ p)
      ∂volume) = ⨍⁻ x in cube (0 : Vec d) (m - 2), ENNReal.ofReal (|v (x + r • e') - v x| ^ p)
        ∂volume := by
  let := neZero_of_model M
  intro u v
  let T : Vec d → Vec d := matVecMul R.1
  let S := cube (0 : Vec d) (m - 2)
  let S' := rotCube R.1 (0 : Vec d) (m - 2)
  let U := cube (0 : Vec d) m
  have hmp : MeasurePreserving T (volume.restrict S) (volume.restrict S') := by
    simpa only [add_zero] using DirichletMap.measurePreserving_cubeMotion R.2 (0 : Vec d)
      (DirichletMap.cube_zero_eq_preimage_rotCube R.2 0 (m - 2))
  let L : Vec d ≃ₜ Vec d := Homeomorph.mk
    ⟨T, matVecMul (matTranspose R.1),
      fun x ↦ by change R.1.transpose.mulVec (R.1.mulVec x) = x
                 rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).1 R.2, Matrix.one_mulVec],
      fun x ↦ by change R.1.mulVec (R.1.transpose.mulVec x) = x
                 rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).1 R.2, Matrix.one_mulVec]⟩
    (Matrix.mulVecLin R.1).continuous_of_finiteDimensional
    (Matrix.mulVecLin (matTranspose R.1)).continuous_of_finiteDimensional
  have hemb : MeasurableEmbedding T := L.measurableEmbedding
  have hvol : volume S = volume S' := by
    have h := hmp.measure_preimage_emb hemb Set.univ
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h
  have heq : (fun x ↦ u (T x)) =ᵐ[volume.restrict U] v :=
    ((solutionFun_rotation_law M hI R m e).2 ω).trans
      (harmonicCubeFun_continuousRepresentative M 0 m _ _).2.symm
  have hsub : S ⊆ U := fun _ hx ↦ (increment_endpoints hr hrm he' hx).1
  have hshift : S ⊆ (fun x ↦ x + r • e') ⁻¹' U := fun _ hx ↦ (increment_endpoints hr hrm he' hx).2
  have hmp' := (measurePreserving_add_right volume (r • e')).restrict_preimage
    (Model.cube_isDomain (0 : Vec d) m).1.measurableSet
  have hshiftEq := ae_restrict_of_ae_restrict_of_subset hshift (hmp'.quasiMeasurePreserving.ae heq)
  rw [setLAverage_eq, setLAverage_eq, ← hvol, ← hmp.lintegral_comp_emb hemb]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hshiftEq, ae_restrict_of_ae_restrict_of_subset hsub heq] with x hx hx'
  have hlin : T (x + r • e') = T x + r • T e' := by
    exact ((Matrix.mulVecLin R.1).map_add x (r • e')).trans
      (congrArg (T x + ·) ((Matrix.mulVecLin R.1).map_smul r e'))
  exact congrArg (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ p)) (congrArg₂ (· - ·)
    ((congrArg u hlin).symm.trans hx) hx')

/-- Theorem 9.3 (joint measurability). The nonnegative interior increment is jointly measurable in
the environment, rotation, cell and offset. The spatial average of the solution functions is
consequently measurable in the environment and rotation. -/
theorem measurable_rotated_increment (M : ABKModel d) (hI : IsRotationInvariant M)
    (m : ℤ) (e e' : Vec d) (he' : vecNorm e' = 1) (r : ℝ) (hr : 0 < r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) (p : ℝ) :
    haveI := neZero_of_model M
    let n : ℤ := ⌈Real.logb 3 r⌉ + 1
    let Ω := ℤ → ShellField d
    let O := Matrix.orthogonalGroup (Fin d) ℝ
    Measurable (fun t : (Ω × O) × cellIndex d n (m - 2) × cube (0 : Vec d) 0 ↦
      let x := triadicLatticePoint n t.2.1.1 + (3 : ℝ) ^ n • t.2.2.1
      let v := shrinkingAverageLimit (fun z ↦
        solutionFun (rotCube t.1.2.1 0 m) (rotCube_isDomain t.1.2.2 0 m) (coeffField M.nu m t.1.1)
          (coeffField_isUniformlyElliptic M.nu_pos m t.1.1 (rotCube_isDomain t.1.2.2 0 m).2)
          e 0 (matVecMul t.1.2.1 z))
      ENNReal.ofReal (|v (x + r • e') - v x| ^ p)) ∧
    Measurable (fun t : Ω × O ↦
      let u := solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m) (coeffField M.nu m t.1)
        (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2) e 0
      ⨍⁻ x in rotCube t.2.1 0 (m - 2),
        ENNReal.ofReal (|u (x + r • matVecMul t.2.1 e') - u x| ^ p) ∂volume) := by
  let := neZero_of_model M
  intro n Ω O
  let W (t : Ω × O) := rotateEnvironment t.2.1 t.1
  let ξ (t : Ω × O) := matVecMul (matTranspose t.2.1) e
  let S := cube (0 : Vec d) (m - 2)
  have hξ : Measurable ξ :=
    (continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const).measurable.comp measurable_snd
  obtain ⟨F, hF, hFV⟩ := exists_measurable_increment_extension M m W ξ hξ
    (measurable_increment_rotated_coeff M hI m) e' he' r hr.le hrm p
  have hn : n ≤ m - 2 := by
    have hs := (Growth.increment_scales m r hr hrm).2.2.2.2
    change n + 2 ≤ m - 2 at hs
    omega
  constructor
  · let x (t : cellIndex d n (m - 2) × cube (0 : Vec d) 0) : Vec d :=
      triadicLatticePoint n t.1.1 + (3 : ℝ) ^ n • t.2.1
    have hlat : Measurable (triadicLatticePoint (d := d) n) := Measurable.of_discrete
    have hx : Measurable x := (hlat.comp (measurable_subtype_coe.comp measurable_fst)).add
      ((measurable_const_smul _).comp (measurable_subtype_coe.comp measurable_snd))
    have hm := hF.comp (measurable_fst.prodMk (hx.comp measurable_snd))
    convert hm using 1
    funext t
    let U := cube (0 : Vec d) m
    let u (z : Vec d) := solutionFun (rotCube t.1.2.1 0 m) (rotCube_isDomain t.1.2.2 0 m)
      (coeffField M.nu m t.1.1)
      (coeffField_isUniformlyElliptic M.nu_pos m t.1.1 (rotCube_isDomain t.1.2.2 0 m).2)
      e 0 (matVecMul t.1.2.1 z)
    let v := shrinkingAverageLimit (harmonicCubeFun M 0 m (W t.1) (ξ t.1))
    have hv := harmonicCubeFun_continuousRepresentative M 0 m (W t.1) (ξ t.1)
    have hae : v =ᵐ[volume.restrict U] u :=
      hv.2.trans ((solutionFun_rotation_law M hI t.1.2 m e).2 t.1.1).symm
    have heq : Set.EqOn (shrinkingAverageLimit u) v U := by
      intro z hz
      obtain ⟨s, hs, hsu⟩ := Metric.isOpen_iff.1 (Model.cube_isDomain (0 : Vec d) m).1 z hz
      have hb : euclideanBall z s ⊆ U := (euclideanBall_subset_metricBall hs).trans hsu
      exact shrinkingAverageLimit_eq_of_local hs (hv.1.mono hb)
        (ae_restrict_of_ae_restrict_of_subset hb hae)
    have hxS := increment_shift_mem hn t.2.1 t.2.2
    obtain ⟨h₀, h₁⟩ := increment_endpoints hr.le hrm he' hxS
    change ENNReal.ofReal (|shrinkingAverageLimit u (x t.2 + r • e') -
      shrinkingAverageLimit u (x t.2)| ^ p) = F (t.1, x t.2)
    rw [heq h₀, heq h₁]
    exact (hFV t.1 (x t.2) hxS).symm
  · have hmS : MeasurableSet S := (Model.cube_isDomain (0 : Vec d) (m - 2)).1.measurableSet
    have hm := (hF.lintegral_prod_right' (ν := volume.restrict S)).const_mul (volume S)⁻¹
    convert hm using 1
    funext t
    rw [increment_laverage_pullback M hI m e e' he' r hr.le hrm p t.1 t.2,
      setLAverage_eq', lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_forall_mem hmS (fun x hx ↦ (hFV t x hx).symm))

end

end AZCondensed.Increments
