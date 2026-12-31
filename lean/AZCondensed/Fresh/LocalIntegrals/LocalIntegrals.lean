module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.cube
public import Mathlib.Probability.Independence.Basic
import AZCondensed.Prelim.FirstShell.FirstShell
import AZCondensed.Fresh.Shell.Colouring
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Model.Basic.Domains
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Local integrals of the zero shell

Adapted from `AnomalousScaling/Prelim/Shell/Independence.lean` (finite-intersection induction).
Adapted from `AnomalousScaling/FirstOrder/OneShell12/CellCentering.lean` (local measurability
argument). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Fresh

variable {d : ℕ}

private theorem localIntegral_measurable {U : Set (Vec d)} (hU : MeasurableSet U) (hfin : volume U ≠ ⊤)
    (g : Vec d → Vec d) (hg : Measurable g) (e : Vec d) :
    Measurable[⨆ x ∈ U, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance]
      (fun ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω 0 x) e)) := by
  let S : MeasurableSpace (ℤ → ShellField d) :=
    ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance
  let : MeasurableSpace (ℤ → ShellField d) := S
  have heval (x : U) : Measurable (fun ω : ℤ → ShellField d ↦ ω 0 x.val) :=
    measurable_iff_comap_le.mpr (le_iSup₂ (f := fun x (_ : x ∈ U) ↦
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance) x.val x.property)
  have hj (i j : Fin d) : Measurable
      (fun p : U × (ℤ → ShellField d) ↦ p.2 0 p.1.val i j) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun x : U ↦ fun ω : ℤ → ShellField d ↦ ω 0 x.val i j)
      (fun ω ↦ (continuous_apply j).comp ((continuous_apply i).comp
        ((ω 0).1.1.continuous.comp continuous_subtype_val)))
      (fun x ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (heval x)))
  have hgg : Measurable (fun p : U × (ℤ → ShellField d) ↦ g p.1.val) :=
    hg.comp (measurable_subtype_coe.comp measurable_fst)
  have hp : Measurable (fun p : U × (ℤ → ShellField d) ↦
      vecDot (g p.1.val) (matVecMul (p.2 0 p.1.val) e)) := by
    unfold vecDot matVecMul
    exact Finset.measurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hgg).mul
        (Finset.measurable_fun_sum _ fun j _ ↦
          ((hj i j).mul_const (e j)))
  let ν : Measure U := Measure.comap Subtype.val volume
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν Set.univ = (Measure.map Subtype.val ν) Set.univ from
        (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).symm,
      map_comap_subtype_coe hU, Measure.restrict_apply_univ]
    exact hfin.lt_top
  have he := hp.stronglyMeasurable.integral_prod_left' (μ := ν)
  change StronglyMeasurable (fun ω : ℤ → ShellField d ↦ ∫ x : U,
    vecDot (g x.val) (matVecMul (ω 0 x.val) e) ∂ν) at he
  have hEq (ω : ℤ → ShellField d) :
      (∫ x : U, vecDot (g x.val) (matVecMul (ω 0 x.val) e) ∂ν) =
        ∫ x in U, vecDot (g x) (matVecMul (ω 0 x) e) :=
    integral_subtype_comap hU (fun x ↦ vecDot (g x) (matVecMul (ω 0 x) e))
  rw [← funext hEq]
  exact he.measurable

private theorem localIntegral_ambient_measurable {U : Set (Vec d)}
    {X : (ℤ → ShellField d) → ℝ}
    (hX : Measurable[⨆ x ∈ U, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance] X) : Measurable X := by
  refine hX.mono (iSup₂_le fun x _ ↦ ?_) le_rfl
  exact ((ShellField.continuous_eval x).measurable.comp
    (ShellField.measurable_shellCoordinate 0)).comap_le

private theorem localIntegral_indep (M : ABKModel d) (hrange : PointRangeDependence M)
    {ι : Type*} (U : ι → Set (Vec d)) (hU : ∀ i, MeasurableSet (U i))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j,
      Real.sqrt d ≤ Book.Ch02.vecNorm (x - y))
    (X : ι → (ℤ → ShellField d) → ℝ)
    (hX : ∀ i, Measurable[⨆ x ∈ U i, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance] (X i)) :
    iIndepFun X M.P.toMeasure := by
  classical
  rw [iIndepFun_iff]
  intro s A hA
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let V : Set (Vec d) := ⋃ j ∈ s, U j
    have hV : MeasurableSet V := s.measurableSet_biUnion fun j _ ↦ hU j
    have hI := hrange (U i) V (hU i) hV (by
      intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hy
      exact hsep i j (fun eq ↦ hi (eq ▸ hj)) x hx y hyj)
    have hAi := (hX i).comap_le _ (hA i (Finset.mem_insert_self _ _))
    have hAs : MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance] (⋂ j ∈ s, A j) :=
      s.measurableSet_biInter fun j hj ↦
        (iSup₂_le fun x hx ↦ le_iSup₂ (f := fun x (_ : x ∈ V) ↦
          MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
          x (Set.mem_iUnion₂.2 ⟨j, hj, hx⟩)) _
          ((hX j).comap_le _ (hA j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, (Indep_iff _ _ _).1 hI _ _ hAi hAs,
      ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))]

private theorem localIntegral_symmetric (M : ABKModel d) (U : Set (Vec d))
    (g : Vec d → Vec d) (e : Vec d)
    (hX : Measurable (fun ω : ℤ → ShellField d ↦
      ∫ x in U, vecDot (g x) (matVecMul (ω 0 x) e))) :
    Measure.map (fun ω : ℤ → ShellField d ↦ ∫ x in U, vecDot (g x) (matVecMul (ω 0 x) e))
        M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ -∫ x in U, vecDot (g x) (matVecMul (ω 0 x) e))
        M.P.toMeasure := by
  let X := fun ω : ℤ → ShellField d ↦ ∫ x in U, vecDot (g x) (matVecMul (ω 0 x) e)
  have hneg : Measure.map (ShellField.negateSequence (d := d)) M.P.toMeasure =
      M.P.toMeasure := congrArg ProbabilityMeasure.toMeasure M.J3.negation
  have heq : X ∘ ShellField.negateSequence = fun ω ↦ -X ω := by
    funext ω
    change (∫ x in U, vecDot (g x) (matVecMul (ShellField.negate (ω 0) x) e)) = _
    simp only [ShellField.negate_apply]
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      simp only [vecDot, matVecMul, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  change Measure.map X M.P.toMeasure = Measure.map (fun ω ↦ -X ω) M.P.toMeasure
  rw [← heq, ← Measure.map_map hX ShellField.measurable_negateSequence, hneg]

private theorem localIntegral_unit_volume (z : Vec d) : volume (cube z 0) = 1 := by
  have h : (volume (cube z 0)).toReal = 1 := by
    simpa only [zpow_zero, one_pow] using Prelim.volume_cube_toReal z 0
  have hfin : volume (cube z 0) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at h
    exact zero_ne_one h
  rw [← ENNReal.ofReal_toReal hfin, h, ENNReal.ofReal_one]

private theorem localIntegral_pointwise (γ : ℝ) (z : Vec d)
    (g : Vec d → Vec d) (hg : MemHilbertVectorL2 (cube z 0) (hilbertifyVecField g))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (j : ShellField d) :
    ‖∫ x in cube z 0, vecDot (g x) (matVecMul (j x) e)‖ₑ ≤
      eLpNorm (hilbertifyVecField g) 2 (volume.restrict (cube z 0)) *
        shellMaximum γ 0 (cube z 0) j := by
  let μ := volume.restrict (cube z 0)
  have hV : μ Set.univ = 1 := by
    change (volume.restrict (cube z 0)) Set.univ = 1
    rw [Measure.restrict_apply_univ, localIntegral_unit_volume]
  have h1 : eLpNorm (hilbertifyVecField g) 1 μ ≤ eLpNorm (hilbertifyVecField g) 2 μ := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hg.aestronglyMeasurable
    simpa only [hV, ENNReal.one_rpow, mul_one] using h
  have hU : MeasurableSet (cube z 0) := (Model.cube_isDomain z 0).1.measurableSet
  have hpoint (x : Vec d) (hx : x ∈ cube z 0) :
      ‖vecDot (g x) (matVecMul (j x) e)‖ₑ ≤
        ‖hilbertifyVecField g x‖ₑ * shellMaximum γ 0 (cube z 0) j := by
    have hdot := Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm (g x) (matVecMul (j x) e)
    have hmat := Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (j x) e
    rw [he, mul_one] at hmat
    have hmax : ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (j x)) ≤
        shellMaximum γ 0 (cube z 0) j := by
      unfold shellMaximum
      refine le_iSup_of_le x (le_iSup_of_le hx ?_)
      simp only [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, zpow_zero, one_mul]
      exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
        (ShellField.matrixDerivativeNorm_nonneg _)).trans (le_add_of_nonneg_right
          (ShellField.matrixSecondDerivativeNorm_nonneg _)))
    rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm]
    change ENNReal.ofReal |vecDot (g x) (matVecMul (j x) e)| ≤
      ENNReal.ofReal (Book.Ch02.vecNorm (g x)) * _
    refine (ENNReal.ofReal_le_ofReal (hdot.trans (mul_le_mul_of_nonneg_left hmat
      (Book.Ch02.vecNorm_nonneg _)))).trans ?_
    rw [ENNReal.ofReal_mul (Book.Ch02.vecNorm_nonneg _)]
    exact mul_le_mul' le_rfl hmax
  calc
    _ ≤ ∫⁻ x, ‖vecDot (g x) (matVecMul (j x) e)‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ‖hilbertifyVecField g x‖ₑ * shellMaximum γ 0 (cube z 0) j ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem hU).mono hpoint)
    _ = eLpNorm (hilbertifyVecField g) 1 μ * shellMaximum γ 0 (cube z 0) j := by
      rw [lintegral_mul_const'' _ hg.aestronglyMeasurable.enorm,
        ← eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
    _ ≤ _ := mul_le_mul' h1 le_rfl

private theorem localIntegral_cube_subset (z : Vec d) (m : ℕ) {b : Fin d → ℤ}
    (hb : (fun i ↦ (b i : ℝ)) ∈ cube (0 : Vec d) (m : ℤ)) :
    cube (z + fun i ↦ (b i : ℝ)) 0 ⊆ cube z (m : ℤ) := by
  have hb' : b ∈ cellIndex d 0 (m : ℤ) := by
    rw [cube, zero_vadd] at hb
    simpa only [cellIndex, Set.mem_ofPred_eq, zpow_zero, one_smul] using hb
  have hm := Prelim.latticePoint_margin (show (0 : ℤ) ≤ m by positivity) hb'
  apply (Prelim.cube_subset_cube_iff (show (0 : ℤ) ≤ m by positivity) _ _).2
  rw [add_sub_cancel_left]
  have hpt : Algsuperdiff.Section4.Support.triadicLatticePoint 0 b = fun i ↦ (b i : ℝ) := by
    funext i
    change (3 : ℝ) ^ (0 : ℤ) * (b i : ℝ) = _
    rw [zpow_zero, one_mul]
  rw [hpt] at hm
  exact hm

private theorem localIntegral_moment_bound (M : ABKModel d) (γ : ℝ) (z : Vec d)
    (g : Vec d → Vec d) (hg : MemHilbertVectorL2 (cube z 0) (hilbertifyVecField g))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (q : ℝ) (hq : 1 ≤ q)
    (hX : Measurable (fun ω : ℤ → ShellField d ↦
      ∫ x in cube z 0, vecDot (g x) (matVecMul (ω 0 x) e))) :
    eLpNorm (fun ω : ℤ → ShellField d ↦ ∫ x in cube z 0, vecDot (g x) (matVecMul (ω 0 x) e))
        (ENNReal.ofReal q) M.P.toMeasure ≤
      eLpNorm (hilbertifyVecField g) 2 (volume.restrict (cube z 0)) *
        (∫⁻ ω, (shellMaximum γ 0 (cube z 0) (ω 0)) ^ q ∂M.P.toMeasure) ^ (1 / q) := by
  let D := eLpNorm (hilbertifyVecField g) 2 (volume.restrict (cube z 0))
  have hD : D ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  calc
    _ ≤ (∫⁻ ω, (D * shellMaximum γ 0 (cube z 0) (ω 0)) ^ q ∂M.P.toMeasure) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
        (localIntegral_pointwise γ z g hg e he (ω 0)) hq0.le) (by positivity)
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le hD),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div, div_self hq0.ne', ENNReal.rpow_one]

/-- Lemma 4.2 (local integrals). For a deterministic zero-trace Sobolev test and a unit vector, the
integrals of its gradient against the zero shell on one residue class of unit cubes are local,
mutually independent, symmetric and have the indicated Lq bounds. -/
theorem localShellIntegrals_indep_symmetric_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (v : ZeroTraceSobolev (cube z (m : ℤ))) (e : Vec d),
        Book.Ch02.vecNorm e = 1 →
      let N := 1 + ⌈Real.sqrt (d : ℝ)⌉₊
      ∀ a : Fin d → Fin N,
        let A := {U : Set (Vec d) | ∃ b : Fin d → ℤ,
          (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
          (∀ i, b i % (N : ℤ) = (a i : ℕ)) ∧ U = cube (z + fun i ↦ (b i : ℝ)) 0}
        let g := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
        let X := fun (U : A) (ω : ℤ → ShellField d) ↦
          ∫ x in U.val, vecDot (g x) (matVecMul (ω 0 x) e)
        iIndepFun X M.P.toMeasure ∧
        ∀ U : A,
          Measurable[⨆ x ∈ U.val, MeasurableSpace.comap
            (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance] (X U) ∧
          Measure.map (X U) M.P.toMeasure = Measure.map (fun ω ↦ -X U ω) M.P.toMeasure ∧
          ∀ q : ℝ, 1 ≤ q →
            MemLp (X U) (ENNReal.ofReal q) M.P.toMeasure ∧
            eLpNorm (X U) (ENNReal.ofReal q) M.P.toMeasure ≤
              ENNReal.ofReal (C * Real.sqrt q) *
                eLpNorm (hilbertifyVecField g) 2 (volume.restrict U.val) := by
  obtain ⟨C, hC, hmoment⟩ := shellMaximum_moment_le d hd
  refine ⟨C, hC, fun M γ cstar hM z m v e he ↦ ?_⟩
  dsimp only
  intro a
  let A := {U : Set (Vec d) | ∃ b : Fin d → ℤ,
    (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
    (∀ i, b i % ((1 + ⌈Real.sqrt (d : ℝ)⌉₊ : ℕ) : ℤ) = (a i : ℕ)) ∧
      U = cube (z + fun i ↦ (b i : ℝ)) 0}
  let g := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
  let X := fun (U : A) (ω : ℤ → ShellField d) ↦
    ∫ x in U.val, vecDot (g x) (matVecMul (ω 0 x) e)
  change iIndepFun X M.P.toMeasure ∧ _
  have hg : Measurable (g : Vec d → Vec d) := (Lp.stronglyMeasurable g).measurable
  have hU (U : A) : MeasurableSet U.val := by
    obtain ⟨b, _, _, h⟩ := U.property
    rw [h]
    exact (Model.cube_isDomain _ _).1.measurableSet
  have hfin (U : A) : volume U.val ≠ ⊤ := by
    obtain ⟨b, _, _, h⟩ := U.property
    rw [h, localIntegral_unit_volume]
    exact ENNReal.one_ne_top
  have hX (U : A) : Measurable[⨆ x ∈ U.val, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance] (X U) :=
    localIntegral_measurable (hU U) (hfin U) g hg e
  refine ⟨localIntegral_indep M hM.2.2 (fun U : A ↦ U.val) hU ?_ X hX, ?_⟩
  · intro U V hne
    exact (Shell.unitCube_residue_partition z m).2.2 a U.val V.val U.property V.property
      (fun eq ↦ hne (Subtype.ext eq))
  · intro U
    have hXm := localIntegral_ambient_measurable (hX U)
    refine ⟨hX U, localIntegral_symmetric M U.val g e hXm, fun q hq ↦ ?_⟩
    obtain ⟨b, hb, _, hUb⟩ := U.property
    let y := z + fun i ↦ (b i : ℝ)
    have hsub := localIntegral_cube_subset z m hb
    have hgL2 : MemHilbertVectorL2 (cube y 0) (hilbertifyVecField g) :=
      (memHilbertVectorL2_hilbertifyVecField (Lp.memLp g)).mono_measure (Measure.restrict_mono hsub le_rfl)
    rw [hUb]
    have hXm' : Measurable (fun ω : ℤ → ShellField d ↦
        ∫ x in cube y 0, vecDot (g x) (matVecMul (ω 0 x) e)) := by
      simpa only [X, hUb] using hXm
    have hm := localIntegral_moment_bound M γ y g hgL2 e he q hq hXm'
    have hB := hmoment γ cstar M hM y 0 0 q hq
    simp only [sub_self, max_self, Int.cast_zero, Real.sqrt_zero, add_zero] at hB
    have hbound := hm.trans (mul_le_mul' le_rfl hB)
    rw [mul_comm] at hbound
    have hmem : MemLp (fun ω : ℤ → ShellField d ↦
        ∫ x in cube y 0, vecDot (g x) (matVecMul (ω 0 x) e))
          (ENNReal.ofReal q) M.P.toMeasure :=
      hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgL2.eLpNorm_lt_top)
    simpa only [X, hUb] using And.intro hmem hbound

end AZCondensed.Fresh
