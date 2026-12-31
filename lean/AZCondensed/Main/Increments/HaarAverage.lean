module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Main.Increments.JointMeasurability
public import AZCondensed.Growth.Basic.IncrementScales
import AZCondensed.Prelim.Misc.HaarMoment
import AZCondensed.Prelim.Haar.SphereLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Haar average of increments

Adapted from `AnomalousScaling/Ext/Increment/Vectors.lean`. The spatial change of variables uses the
grid cells before the moment is integrated over the environment, rotation and offset.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise

namespace AZCondensed.Increments

noncomputable section

variable {d : ℕ}

/-- The unit offset cube has volume one. -/
theorem increment_offset_measure_univ :
    (Measure.comap (Subtype.val : cube (0 : Vec d) 0 → Vec d) volume) Set.univ = 1 := by
  let S := cube (0 : Vec d) 0
  let j : S → Vec d := Subtype.val
  have hS : MeasurableSet S := (Model.cube_isDomain (0 : Vec d) 0).1.measurableSet
  change (Measure.comap j volume) Set.univ = 1
  calc
    _ = volume (j '' Set.univ) := comap_subtype_coe_apply hS volume Set.univ
    _ = volume S := by simp only [j, Set.image_univ, Subtype.range_coe]
    _ = ENNReal.ofReal ((volume S).toReal) :=
      (ENNReal.ofReal_toReal (Model.cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne).symm
    _ = _ := by change ENNReal.ofReal ((volume (cube (0 : Vec d) 0)).toReal) = _
                rw [Prelim.volume_cube_toReal]
                simp

private theorem measurable_increment_constant_slope (M : ABKModel d) (m : ℤ) (ξ : Vec d) :
    Measurable (fun t : (ℤ → ShellField d) × cube (0 : Vec d) m ↦
      shrinkingAverageLimit (harmonicCubeFun M 0 m t.1 ξ) t.2.1) := by
  let Ω := ℤ → ShellField d
  let a (t : Ω × Vec d) : Mat d := coeffField M.nu m t.1 t.2
  have ha : Measurable a := measurable_increment_coeff M m
  have hW (x : Vec d) : Measurable (fun ω : Ω ↦ coeffField M.nu m ω x) := by
    change Measurable (a ∘ fun ω : Ω ↦ (ω, x))
    exact ha.comp measurable_prodMk_right
  exact measurable_harmonicCubeFun_representative M m (id : Ω → Ω) (fun _ ↦ ξ) measurable_const hW

private theorem measurable_increment_offset_difference {Ω U V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (f : Ω × U → ℝ) (hf : Measurable f) (x₀ x₁ : V → U)
    (hx₀ : Measurable x₀) (hx₁ : Measurable x₁) (r : ℝ) :
    Measurable (fun t : Ω × V ↦ (f (t.1, x₁ t.2) - f (t.1, x₀ t.2)) / r) :=
  ((hf.comp (measurable_id.prodMap hx₁)).sub (hf.comp (measurable_id.prodMap hx₀))).div_const r

private theorem measurable_offset_vector (M : ABKModel d) (n m : ℤ) (e' : Vec d)
    (he' : vecNorm e' = 1) (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5))
    (hn : n ≤ m - 2) (hrl : (3 : ℝ) ^ (n - 2) < r) (hru : r ≤ (3 : ℝ) ^ (n - 1))
    (y : cellIndex d n (m - 2)) :
    Measurable (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
      observationVector M n e' (some ⟨(r, t.2.1), hrl, hru, t.2.2⟩)
        0 m (triadicLatticePoint n y.1) t.1) := by
  let V := cube (0 : Vec d) 0
  let U := cube (0 : Vec d) m
  let x (υ : V) := triadicLatticePoint n y.1 + (3 : ℝ) ^ n • υ.1
  have hmem (υ : V) := increment_endpoints hr.le hrm he' (increment_shift_mem hn y υ)
  let x₀ (υ : V) : U := ⟨x υ, (hmem υ).1⟩
  let x₁ (υ : V) : U := ⟨x υ + r • e', (hmem υ).2⟩
  have hx : Measurable x := (measurable_const_smul _ |>.const_add _).comp measurable_subtype_coe
  have hx₀ : Measurable x₀ := hx.subtype_mk
  have hx₁ : Measurable x₁ := (hx.add_const _).subtype_mk
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact measurable_increment_offset_difference _ (measurable_increment_constant_slope M m (Pi.single i 1))
    x₀ x₁ hx₀ hx₁ r

private theorem lintegral_increment_projection (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (e v : Vec d) (he : vecNorm e = 1) :
    (∫⁻ R : Matrix.orthogonalGroup (Fin d) ℝ,
      ENNReal.ofReal (|vecDot v (matVecMul (matTranspose R.1) e)| ^ p) ∂haarO d) =
      ENNReal.ofReal (kappa d p) * ENNReal.ofReal (vecNorm v ^ p) := by
  have h (R : Matrix.orthogonalGroup (Fin d) ℝ) :
      vecDot v (matVecMul (matTranspose R.1) e) = vecDot (matVecMul R.1 v) e := by
    change dotProduct v (R.1.transpose.mulVec e) = dotProduct (R.1.mulVec v) e
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp_rw [h]
  obtain ⟨hi, hI, hk, -⟩ := Misc.integral_haarO_projected_moment hd hp e v
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    hI, he, Real.one_rpow, mul_one, ENNReal.ofReal_mul hk.le]

private theorem observationMoment_increment_sum (M : ABKModel d) {n m : ℤ} (hn : n ≤ m - 2)
    (e' : Vec d) (obs : Observation d n) (p : ℝ) [Fintype (cellIndex d n (m - 2))] :
    observationMoment M n e' obs p m 0 = ∫⁻ ω,
      (Fintype.card (cellIndex d n (m - 2)) : ℝ≥0∞)⁻¹ *
        ∑ y : cellIndex d n (m - 2),
          ENNReal.ofReal (vecNorm (observationVector M n e' obs 0 m (triadicLatticePoint n y.1) ω) ^ p)
          ∂M.P.toMeasure := by
  have hcard : (0 : ℝ) < Fintype.card (cellIndex d n (m - 2)) := by
    exact_mod_cast (show 0 < Fintype.card (cellIndex d n (m - 2)) by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Prelim.ncard_cellIndex hn]
      positivity)
  unfold observationMoment
  have hz : (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by ext i; simp
  simp only [hz, smul_zero, latticeAverage, zero_add, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _), ENNReal.div_eq_inv_mul]
  rfl

private theorem measurable_increment_projection {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → Vec d} (hf : Measurable f) (hg : Measurable g) (p : ℝ) :
    Measurable (fun t ↦ ENNReal.ofReal (|vecDot (f t) (g t)| ^ p)) := by
  refine ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ?_).pow_const p)
  unfold vecDot
  exact Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private theorem measurable_increment_offset_projection {Ω O V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace V]
    {v : Ω × V → Vec d} (hv : Measurable v) {ξ : O → Vec d} (hξ : Measurable ξ) (p : ℝ) :
    Measurable (fun t : (Ω × O) × V ↦ ENNReal.ofReal (|vecDot (v (t.1.1, t.2)) (ξ t.1.2)| ^ p)) :=
  measurable_increment_projection (hv.comp (measurable_fst.fst.prodMk measurable_snd))
    (hξ.comp measurable_fst.snd) p

private theorem lintegral_increment_average {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (a : ℝ≥0∞) {f : J → Ω → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    (∫⁻ x, a * ∑ j : J, f j x ∂μ) = a * ∑ j : J, ∫⁻ x, f j x ∂μ := by
  calc
    _ = a * (∫⁻ x, ∑ j : J, f j x ∂μ) :=
      lintegral_const_mul a (Finset.measurable_sum Finset.univ fun j _ ↦ hf j)
    _ = _ := congrArg (a * ·) (lintegral_finsetSum Finset.univ fun j _ ↦ hf j)

private theorem lintegral_increment_rotate_offset {Ω O V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace V]
    {μ : Measure Ω} {ρ : Measure O} {ν : Measure V} [SFinite μ] [SFinite ρ] [SFinite ν]
    {G : (Ω × O) × V → ℝ≥0∞} (hG : Measurable G)
    {K : Ω × O → ℝ≥0∞} (hK : Measurable K)
    (act : O → Ω → Ω) (hact : ∀ R, MeasurePreserving (act R) μ μ)
    (q : ℝ≥0∞) (hq : q ≠ ⊤)
    (heq : ∀ ω R, K (ω, R) = q * ∫⁻ υ, G ((act R ω, R), υ) ∂ν) :
    (∫⁻ ω, ∫⁻ R, K (ω, R) ∂ρ ∂μ) = q * ∫⁻ υ, ∫⁻ ω, ∫⁻ R, G ((ω, R), υ) ∂ρ ∂μ ∂ν := by
  let L (t : Ω × O) := ∫⁻ υ, G (t, υ) ∂ν
  have hL : Measurable L := hG.lintegral_prod_right'
  have hstat (R : O) : (∫⁻ ω, K (ω, R) ∂μ) = ∫⁻ ω, q * L (ω, R) ∂μ := by
    refine (lintegral_congr fun ω ↦ heq ω R).trans ?_
    exact (hact R).lintegral_comp ((hL.comp measurable_prodMk_right).const_mul q)
  rw [lintegral_lintegral_swap (μ := μ) (ν := ρ) (f := fun ω R ↦ K (ω, R)) hK.aemeasurable]
  simp_rw [hstat]
  rw [lintegral_lintegral_swap (μ := ρ) (ν := μ) (f := fun R ω ↦ q * L (ω, R))
    ((hL.const_mul q).comp measurable_swap).aemeasurable]
  simp_rw [lintegral_const_mul' q _ hq]
  congr 1
  rw [← lintegral_prod L hL.aemeasurable]
  exact (lintegral_lintegral_swap (μ := μ.prod ρ) (ν := ν)
    (f := fun t υ ↦ G (t, υ)) hG.aemeasurable).trans
    (lintegral_congr fun υ ↦ lintegral_prod _ (hG.comp measurable_prodMk_right).aemeasurable)

variable (inc_vector : ∀ {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
    (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (_hyz : y ∈ cube z (m - 2))
    (obs : Observation d n)
    (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
        (harmonicCubeGrad M z m ω ξ))

include inc_vector in
private theorem increment_laverage_grid_projection (M : ABKModel d) (hI : IsRotationInvariant M)
    (e e' : Vec d) (he' : vecNorm e' = 1) (p : ℝ) (m : ℤ) (r : ℝ) (hr : 0 < r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) (ω : ℤ → ShellField d) (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    haveI := neZero_of_model M
    let n : ℤ := ⌈Real.logb 3 r⌉ + 1
    let hrs := Growth.increment_scales m r hr hrm
    ∀ [Fintype (cellIndex d n (m - 2))],
    let u := solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0
    let ξ := matVecMul (matTranspose R.1) e
    let η := rotateEnvironment R.1 ω
    (⨍⁻ x in rotCube R.1 0 (m - 2), ENNReal.ofReal (|u (x + r • matVecMul R.1 e') - u x| ^ p)
      ∂volume) = ENNReal.ofReal (r ^ p) * ((Fintype.card (cellIndex d n (m - 2)) : ℝ≥0∞)⁻¹ *
        ∑ y : cellIndex d n (m - 2), ∫⁻ υ : cube (0 : Vec d) 0,
          ENNReal.ofReal (|vecDot (observationVector M n e' (some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩)
            0 m (triadicLatticePoint n y.1) η) ξ| ^ p) ∂Measure.comap Subtype.val volume) := by
  classical
  let := neZero_of_model M
  intro n hrs inst u ξ η
  let S := cube (0 : Vec d) (m - 2)
  let V := cube (0 : Vec d) 0
  let J := cellIndex d n (m - 2)
  let Q := ENNReal.ofReal (r ^ p)
  let obs (υ : V) : Observation d n := some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩
  let v (y : J) (υ : V) := observationVector M n e' (obs υ) 0 m (triadicLatticePoint n y.1) η
  let P (y : J) (υ : V) := ENNReal.ofReal (|vecDot (v y υ) ξ| ^ p)
  have hn₂ : n + 2 ≤ m - 2 := hrs.2.2.2.2
  have hn : n ≤ m - 2 := by omega
  let w := shrinkingAverageLimit (harmonicCubeFun M 0 m η ξ)
  obtain ⟨F, hF, hFV⟩ := exists_measurable_increment_extension M m (fun _ : Unit ↦ η)
    (fun _ ↦ ξ) measurable_const (fun _ ↦ measurable_const) e' he' r hr.le hrm p
  let f (x : Vec d) := F ((), x)
  have hf : Measurable f := hF.comp measurable_prodMk_left
  have hS : MeasurableSet S := (Model.cube_isDomain (0 : Vec d) (m - 2)).1.measurableSet
  have hspatial : (⨍⁻ x in S, ENNReal.ofReal (|w (x + r • e') - w x| ^ p) ∂volume) =
      ⨍⁻ x in S, f x ∂volume :=
    setLAverage_congr_fun hS (fun x hx ↦ (hFV () x hx).symm)
  rw [increment_laverage_pullback M hI m e e' he' r hr.le hrm p ω R, hspatial,
    increment_laverage_partition hn hf]
  have hcell (y : J) (υ : V) : f (triadicLatticePoint n y.1 + (3 : ℝ) ^ n • υ.1) =
      Q * P y υ := by
    let x := triadicLatticePoint n y.1 + (3 : ℝ) ^ n • υ.1
    have hz : ∃ k : Fin d → ℤ, (0 : Vec d) = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ) :=
      ⟨0, by ext i; simp⟩
    have hy : triadicLatticePoint n y.1 ∈ cube 0 (m - 2) := by
      rw [cube, zero_vadd]
      exact y.2
    have hdot := inc_vector M n m 0 (triadicLatticePoint n y.1) e' ξ (by omega)
      hz ⟨y.1, rfl⟩ hy (obs υ) (fun _ ↦ he') η
    change vecDot (v y υ) ξ = (w (x + r • e') - w x) / r at hdot
    change F ((), x) = Q * P y υ
    rw [hFV () x (increment_shift_mem hn y υ)]
    change ENNReal.ofReal (|w (x + r • e') - w x| ^ p) =
      Q * ENNReal.ofReal (|vecDot (v y υ) ξ| ^ p)
    rw [hdot, abs_div, abs_of_pos hr, Real.div_rpow (abs_nonneg _) hr.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1
    field_simp [(Real.rpow_pos_of_pos hr p).ne']
  simp_rw [hcell, lintegral_const_mul' Q _ ENNReal.ofReal_ne_top, ← Finset.mul_sum]
  rw [mul_left_comm]

include inc_vector in
/-- Equation (9.16). The increment structure function is the unit-offset integral of the expected
arithmetic mean of the increment-vector moments. -/
theorem incrementStructure_eq_offset_integral_of_inputs (M : ABKModel d) (hI : IsRotationInvariant M)
    (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ) (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    (hp : 2 ≤ p) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)) :
    let n : ℤ := ⌈Real.logb 3 r⌉ + 1
    let hrs := Growth.increment_scales m r hr hrm
    incrementStructure M e e' p m r he he' hp hr hrm =
      ∫⁻ υ : cube (0 : Vec d) 0,
        observationMoment M n e' (some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩) p m 0
        ∂Measure.comap Subtype.val volume := by
  classical
  let := neZero_of_model M
  intro n hrs
  let Ω := ℤ → ShellField d
  let O := Matrix.orthogonalGroup (Fin d) ℝ
  let V := cube (0 : Vec d) 0
  let ν : Measure V := Measure.comap Subtype.val volume
  let : IsProbabilityMeasure ν := ⟨increment_offset_measure_univ⟩
  let := isProbabilityMeasure_haarO (d := d)
  let μ := M.P.toMeasure
  let ρ := haarO d
  let ξ (R : O) := matVecMul (matTranspose R.1) e
  have hξ : Measurable ξ := (continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const).measurable
  have hn : n ≤ m - 2 := by have := hrs.2.2.2.2; omega
  let J := cellIndex d n (m - 2)
  let : Fintype J := (finite_increment_grid hn).fintype
  let a : ℝ≥0∞ := (Fintype.card J : ℝ≥0∞)⁻¹
  let Q : ℝ≥0∞ := ENNReal.ofReal (r ^ p)
  let obs (υ : V) : Observation d n := some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩
  let v (y : J) (t : Ω × V) := observationVector M n e' (obs t.2) 0 m (triadicLatticePoint n y.1) t.1
  let P (y : J) (t : (Ω × O) × V) := ENNReal.ofReal (|vecDot (v y (t.1.1, t.2)) (ξ t.1.2)| ^ p)
  have hv (y : J) : Measurable (v y) :=
    measurable_offset_vector M n m e' he' r hr hrm hn hrs.1 hrs.2.1 y
  have hP (y : J) : Measurable (P y) := measurable_increment_offset_projection (hv y) hξ p
  let G (t : (Ω × O) × V) := a * ∑ y : J, P y t
  have hG : Measurable G := (Finset.measurable_sum _ fun y _ ↦ hP y).const_mul a
  let K (t : Ω × O) :=
    let u := solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m) (coeffField M.nu m t.1)
      (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2) e 0
    ⨍⁻ x in rotCube t.2.1 0 (m - 2), ENNReal.ofReal (|u (x + r • matVecMul t.2.1 e') - u x| ^ p)
      ∂volume
  have hK : Measurable K := (measurable_rotated_increment M hI m e e' he' r hr hrm p).2
  have hgrid (ω : Ω) (R : O) : K (ω, R) = Q * ∫⁻ υ, G ((rotateEnvironment R.1 ω, R), υ) ∂ν := by
    let η := rotateEnvironment R.1 ω
    have hb : K (ω, R) = Q * (a * ∑ y : J, ∫⁻ υ, P y ((η, R), υ) ∂ν) :=
      increment_laverage_grid_projection inc_vector M hI e e' he' p m r hr hrm ω R
    exact hb.trans (congrArg (Q * ·) (lintegral_increment_average ν a
      (fun y ↦ (hP y).comp measurable_prodMk_left)).symm)
  have hswap := lintegral_increment_rotate_offset (μ := μ) (ρ := ρ) (ν := ν) hG hK
    (fun R ω ↦ rotateEnvironment R.1 ω) (fun R ↦ (solutionFun_rotation_law M hI R m e).1)
    Q ENNReal.ofReal_ne_top hgrid
  let k := ENNReal.ofReal (kappa d p)
  have hHaar (ω : Ω) (υ : V) : (∫⁻ R, G ((ω, R), υ) ∂ρ) =
      k * (a * ∑ y : J, ENNReal.ofReal (vecNorm (v y (ω, υ)) ^ p)) := by
    have hm (y : J) : Measurable (fun R : O ↦ P y ((ω, R), υ)) :=
      (hP y).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    calc
      _ = a * ∑ y : J, ∫⁻ R : O, P y ((ω, R), υ) ∂ρ := lintegral_increment_average ρ a hm
      _ = a * ∑ y : J, k * ENNReal.ofReal (vecNorm (v y (ω, υ)) ^ p) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ ↦ lintegral_increment_projection
          M.shellPrefix.dimension (by linarith) e (v y (ω, υ)) he
      _ = _ := by rw [← Finset.mul_sum, mul_left_comm]
  let S (υ : V) := observationMoment M n e' (obs υ) p m 0
  have hS (υ : V) : (∫⁻ ω, ∫⁻ R, G ((ω, R), υ) ∂ρ ∂μ) = k * S υ := by
    calc
      _ = ∫⁻ ω, k * (a * ∑ y : J, ENNReal.ofReal (vecNorm (v y (ω, υ)) ^ p)) ∂μ :=
        lintegral_congr fun ω ↦ hHaar ω υ
      _ = _ := (lintegral_const_mul' k _ ENNReal.ofReal_ne_top).trans
        (congrArg (k * ·) (observationMoment_increment_sum M hn e' (obs υ) p).symm)
  have hU : (∫⁻ υ, ∫⁻ ω, ∫⁻ R, G ((ω, R), υ) ∂ρ ∂μ ∂ν) = k * ∫⁻ υ, S υ ∂ν :=
    (lintegral_congr hS).trans (lintegral_const_mul' k _ ENNReal.ofReal_ne_top)
  have hk := (Misc.integral_haarO_projected_moment M.shellPrefix.dimension (by linarith : 1 ≤ p) e e').2.2.1
  have hscale : 0 < kappa d p * r ^ p := mul_pos hk (Real.rpow_pos_of_pos hr _)
  have hQk : Q * k = ENNReal.ofReal (kappa d p * r ^ p) := by
    dsimp [Q, k]
    rw [mul_comm, ← ENNReal.ofReal_mul hk.le]
  change ENNReal.ofReal (kappa d p * r ^ p)⁻¹ * (∫⁻ ω, ∫⁻ R, K (ω, R) ∂ρ ∂μ) = ∫⁻ υ, S υ ∂ν
  rw [hswap, hU, ← mul_assoc Q, hQk, ENNReal.ofReal_inv_of_pos hscale, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hscale) ENNReal.ofReal_ne_top, one_mul]

end

end AZCondensed.Increments
