module

public import AZCondensed.Fresh.AppShell.NestedScaling
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import AZCondensed.Fresh.AppShell.PointLaw
import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Fresh.Covariance.HarmonicEstimate
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! Compact sup estimates for the nested unit-shell solutions. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open Algsuperdiff.Section3.Provider.Diffusivity
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open AZCondensed.Fresh.Covariance
open scoped ENNReal Pointwise Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Centred triadic cubes are nested in the scale. -/
theorem covariance_shell_nested_center {m N : ℤ} (hm : m ≤ N) :
    cube (0 : Vec d) m ⊆ cube (0 : Vec d) N := by
  apply (Prelim.cube_subset_cube_iff hm 0 0).2
  rw [sub_self, norm_zero, mul_zero, sub_nonneg]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm

omit [NeZero d] in
private theorem covariance_continuous_norm :
    Continuous (matrixOperatorNorm (d := d)) := by
  change Continuous (fun A : Mat d ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖)
  exact ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).norm

private noncomputable def covariance_nested_on (m : ℤ) (j : ShellField d)
    (y : cube (0 : Vec d) m) : Mat d :=
  oneShellTensorAt 0 (m + 1) j ⟨y.1, covariance_shell_nested_center (by omega) y.2⟩ -
    oneShellTensorAt 0 m j y

private noncomputable def covariance_nested_ext (m : ℤ) (j : ShellField d) (y : Vec d) : Mat d := by
  classical
  exact if hy : y ∈ cube (0 : Vec d) m then covariance_nested_on m j ⟨y, hy⟩ else 0

private theorem covariance_nested_on_continuous (m : ℤ) (j : ShellField d) :
    Continuous (covariance_nested_on m j) := by
  let Q := cube (0 : Vec d) m
  let Q' := cube (0 : Vec d) (m + 1)
  have he : Continuous (fun y : Q ↦ (⟨y.1, covariance_shell_nested_center (by omega) y.2⟩ : Q')) :=
    continuous_subtype_val.subtype_mk _
  exact ((one_shell_tensor_at_continuous_ae_eq 0 (m + 1) j).1.comp he).sub
    (one_shell_tensor_at_continuous_ae_eq 0 m j).1

private theorem covariance_nested_ext_apply (m : ℤ) (j : ShellField d) (y : cube (0 : Vec d) m) :
    covariance_nested_ext m j y.1 = covariance_nested_on m j y := by
  unfold covariance_nested_ext
  exact dite_eq_left y.2

private theorem covariance_nested_on_measurable (m : ℤ) :
    Measurable (fun p : cube (0 : Vec d) m × ShellField d ↦ covariance_nested_on m p.2 p.1) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ)
    infer_instance
  apply measurable_uncurry_of_continuous_of_measurable (covariance_nested_on_continuous m)
  intro x
  have h₁ := measurable_one_shell_tensor_at 0 (m + 1)
    ⟨x.1, covariance_shell_nested_center (by omega) x.2⟩
  have h₀ := measurable_one_shell_tensor_at 0 m x
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro l
  exact ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp h₁)).sub
    ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp h₀))

private theorem covariance_nested_ext_measurable (m : ℤ) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦ covariance_nested_ext m (p.1 0) p.2) := by
  let Ω := ℤ → ShellField d
  let Q := cube (0 : Vec d) m
  let S : Set (Ω × Vec d) := {p | p.2 ∈ Q}
  have hmS : MeasurableSet S := measurable_snd (show MeasurableSet Q from
    (Model.cube_isDomain (0 : Vec d) m).1.measurableSet)
  apply measurable_of_restrict_of_restrict_compl hmS
  · have hfst : Measurable (fun p : S ↦ (⟨p.1.2, p.2⟩ : Q)) :=
      (measurable_snd.comp measurable_subtype_coe).subtype_mk
    have hsnd : Measurable (fun p : S ↦ p.1.1 0) :=
      (ShellField.measurable_shellCoordinate 0).comp (measurable_fst.comp measurable_subtype_coe)
    have h : S.domRestrict (fun p ↦ covariance_nested_ext m (p.1 0) p.2) =
        fun p : S ↦ covariance_nested_on m (p.1.1 0) ⟨p.1.2, p.2⟩ :=
      funext fun p ↦ covariance_nested_ext_apply m (p.1.1 0) ⟨p.1.2, p.2⟩
    let L (p : S) : Q × ShellField d := (⟨p.1.2, p.2⟩, p.1.1 0)
    have hL : Measurable L := hfst.prodMk hsnd
    have hg : Measurable (fun p : S ↦ covariance_nested_on m (L p).2 (L p).1) :=
      (covariance_nested_on_measurable m).comp hL
    exact h.symm ▸ hg
  · have h : Sᶜ.domRestrict (fun p ↦ covariance_nested_ext m (p.1 0) p.2) =
        fun _ : (Sᶜ : Set (Ω × Vec d)) ↦ (0 : Mat d) := by
      funext p
      change covariance_nested_ext m (p.1.1 0) p.1.2 = 0
      unfold covariance_nested_ext
      exact dite_eq_right p.2
    rw [h]
    exact measurable_const

private theorem covariance_nested_ext_continuousOn (m : ℤ) (j : ShellField d) :
    ContinuousOn (covariance_nested_ext m j) (cube (0 : Vec d) m) := by
  apply continuousOn_iff_continuous_domRestrict.2
  have h : (fun y : cube (0 : Vec d) m ↦ covariance_nested_ext m j y.1) =
      covariance_nested_on m j := funext (covariance_nested_ext_apply m j)
  change Continuous (fun y : cube (0 : Vec d) m ↦ covariance_nested_ext m j y.1)
  rw [h]
  exact covariance_nested_on_continuous m j

private theorem covariance_nested_ext_entries (m : ℤ) (j : ShellField d) (i l : Fin d) :
    IsWeaklyHarmonicOn (cube (0 : Vec d) m) (fun y ↦ covariance_nested_ext m j y i l) ∧
      LocallyIntegrable (fun y ↦ covariance_nested_ext m j y i l) volume := by
  let Q := cube (0 : Vec d) m
  have hQ' : Q ⊆ cube (0 : Vec d) (m + 1) := covariance_shell_nested_center (by omega)
  have hQopen : IsOpen Q := (Model.cube_isDomain 0 m).1
  let f := covariance_nested_ext m j
  have ha :
      ∀ᵐ y ∂volume.restrict Q, f y i l =
        oneShellTensor 0 (m + 1) (j) y i l - oneShellTensor 0 m (j) y i l := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet, (one_shell_tensor_at_continuous_ae_eq 0 m (j)).2,
      ae_restrict_of_ae_restrict_of_subset hQ' (one_shell_tensor_at_continuous_ae_eq 0 (m + 1) (j)).2]
      with y h h₀ h₁
    change covariance_nested_ext m j y i l = _
    rw [covariance_nested_ext_apply m j ⟨y, h⟩]
    simp only [covariance_nested_on, h₀ h, h₁ (hQ' h), Matrix.sub_apply]
  have hw : IsWeaklyHarmonicOn Q (fun y ↦ f y i l) := by
    intro φ hφ hcφ hsφ
    have hm := (mem_cube_and_margin_of_norm_le (0 : Vec d) 0 m (by simp; positivity)).2
    have hp := ((one_shell_tensor_nested_harmonic 0 m (m + 1) hQ' (j)
      ⟨0, (mem_cube_and_margin_of_norm_le (0 : Vec d) 0 m (by simp; positivity)).1⟩ hm).2
      (Pi.single l 1) i).1 φ hφ hcφ hsφ
    have hb (A : Mat d) : matVecMul A (Pi.single l 1) i = A i l :=
      congrFun (Matrix.mulVec_single_one A l) i
    simp_rw [hb] at hp
    exact (integral_congr_ae (ha.mono fun y hy ↦ congrArg (· * euclideanCoordLaplacian φ y) hy)).trans hp
  have hlocal : LocallyIntegrable (fun y ↦ f y i l) volume := by
    have hmem (n : ℤ) : MemLp (fun y ↦ oneShellTensor 0 n (j) y i l) 2
        (volume.restrict (cube (0 : Vec d) n)) := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
        (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (oneShellSolution 0 n j (Pi.single l 1)))))
      have he : (fun y ↦ oneShellTensor 0 n j y i l) = _ := funext fun y ↦ one_shell_tensor_entry 0 n j y i l
      rw [he]
      exact h
    let : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.2 (Model.cube_isDomain 0 m).2.1.measure_lt_top.ne
    have hi := (((hmem (m + 1)).mono_measure (Measure.restrict_mono hQ' le_rfl)).sub
      (hmem m)).integrable (by norm_num)
    have hfi : IntegrableOn (fun y ↦ f y i l) Q := hi.congr ((Filter.EventuallyEq.symm ha) : _ =ᵐ[volume.restrict Q] _)
    exact ((hfi.integrable_indicator hQopen.measurableSet).congr
      (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ Q
        · exact indicator_of_mem hy _
        · change Q.indicator (fun y ↦ f y i l) y = f y i l
          have h : y ∉ cube (0 : Vec d) m := hy
          simp only [indicator_of_notMem hy, f, covariance_nested_ext, dite_eq_right h, Matrix.zero_apply])).locallyIntegrable
  exact ⟨hw, hlocal⟩

private theorem covariance_nested_unit_sup (C : ℝ) (hC : 0 < C)
    (hmean : ∀ {U : Set (Vec d)} {u : Vec d → ℝ} {x : Vec d},
      euclideanClosedBall x 1 ⊆ U → LocallyIntegrable u volume → ContinuousOn u U →
      IsWeaklyHarmonicOn U u → |u x| ≤ C * ∫ y in euclideanBall x 1, |u y|)
    (M : ABKModel d) (m : ℤ) {K : Set (Vec d)} (hK : IsCompact K)
    (hmargin : ∀ y ∈ K + euclideanClosedBall 0 1, ‖y‖ ≤ (3 : ℝ) ^ m / 4)
    {B : ℝ≥0∞}
    (hbound : ∀ (y : cube (0 : Vec d) m), y.1 ∈ K + euclideanBall 0 1 →
      (∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (matrixOperatorNorm
        (oneShellTensorAt 0 (m + 1) (ω 0) ⟨y.1, covariance_shell_nested_center (by omega) y.2⟩ -
          oneShellTensorAt 0 m (ω 0) y)) ∂M.P.toMeasure) ≤ B) :
    let Q := cube (0 : Vec d) m
    let hKQ : K ⊆ Q := fun x hx ↦ (mem_cube_and_margin_of_norm_le 0 x m (by
      have hh := hmargin x ⟨x, hx, 0, by simp [euclideanClosedBall, euclideanSqDist_self], add_zero x⟩
      simpa only [sub_zero] using hh)).1
    (∫⁻ ω : ℤ → ShellField d, ⨆ x : K, ENNReal.ofReal (matrixOperatorNorm
      (oneShellTensorAt 0 (m + 1) (ω 0)
          ⟨x.1, covariance_shell_nested_center (by omega) (hKQ x.2)⟩ -
        oneShellTensorAt 0 m (ω 0) ⟨x.1, hKQ x.2⟩)) ∂M.P.toMeasure) ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * C) * (volume (K + euclideanBall 0 1) * B) := by
  classical
  intro Q hKQ
  let S := K + euclideanBall (0 : Vec d) 1
  let T := K + euclideanClosedBall (0 : Vec d) 1
  have hST : S ⊆ T := add_subset_add_left (by
    simpa only [abs_one] using euclideanBall_subset_euclideanClosedBall_abs (0 : Vec d) (1 : ℝ))
  have hTQ : T ⊆ Q := fun y hy ↦ (mem_cube_and_margin_of_norm_le 0 y m
    (by simpa only [sub_zero] using hmargin y hy)).1
  have hsQ := hST.trans hTQ
  let μ := M.P.toMeasure
  let D (ω : ℤ → ShellField d) (y : Q) : Mat d := covariance_nested_on m (ω 0) y
  let f (ω : ℤ → ShellField d) (y : Vec d) := covariance_nested_ext m (ω 0) y
  have hmf : Measurable (Function.uncurry f) := covariance_nested_ext_measurable m
  have hc (ω : ℤ → ShellField d) : ContinuousOn (f ω) Q :=
    covariance_nested_ext_continuousOn m (ω 0)
  have hS : MeasurableSet S := (isOpen_euclideanBall 0 1).add_left.measurableSet
  have hTC : IsCompact T := hK.add (isCompact_euclideanClosedBall _ (by norm_num))
  have hn (ω : ℤ → ShellField d) : IntegrableOn (fun y ↦ matrixOperatorNorm (f ω y)) S :=
    ((covariance_continuous_norm.comp_continuousOn ((hc ω).mono hTQ)).integrableOn_compact hTC).mono_set hST
  have hBalls (x : K) :
      euclideanClosedBall x.1 1 ⊆ T ∧ euclideanBall x.1 1 ⊆ S := by
    constructor
    · intro y hy
      exact ⟨x.1, x.2, y - x.1, by simpa [euclideanClosedBall, euclideanSqDist] using hy,
        by change x.1 + (y - x.1) = y; rw [add_comm, sub_add_cancel]⟩
    · intro y hy
      exact ⟨x.1, x.2, y - x.1, by simpa [euclideanBall, euclideanSqDist] using hy,
        by change x.1 + (y - x.1) = y; rw [add_comm, sub_add_cancel]⟩
  have hdom (ω : ℤ → ShellField d) (x : K) : matrixOperatorNorm (D ω ⟨x.1, hKQ x.2⟩) ≤
      (d : ℝ) ^ 2 * C * ∫ y in S, matrixOperatorNorm (f ω y) := by
    have hi (i l : Fin d) : |f ω x.1 i l| ≤ C * ∫ y in S, matrixOperatorNorm (f ω y) := by
      obtain ⟨hw, hlocal⟩ := covariance_nested_ext_entries m (ω 0) i l
      have h := hmean ((hBalls x).1.trans hTQ) hlocal
        ((continuous_apply l).comp_continuousOn ((continuous_apply i).comp_continuousOn (hc ω))) hw
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      have hBall : euclideanBall x.1 1 ⊆ euclideanClosedBall x.1 1 := by
        simpa only [abs_one] using euclideanBall_subset_euclideanClosedBall_abs x.1 (1 : ℝ)
      have hi' : IntegrableOn (fun y ↦ f ω y i l) (euclideanBall x.1 1) :=
        (hlocal.integrableOn_isCompact (isCompact_euclideanClosedBall x.1
          (by norm_num : (0 : ℝ) ≤ 1))).mono_set hBall
      refine (setIntegral_mono_on hi'.abs ((hn ω).mono_set (hBalls x).2)
        (isOpen_euclideanBall _ _).measurableSet
        (fun y _ ↦ abs_entry_le_matrixOperatorNorm (f ω y) i l)).trans ?_
      exact setIntegral_mono_set (hn ω) (ae_of_all _ fun _ ↦ matrixOperatorNorm_nonneg _)
        (ae_of_all _ (hBalls x).2)
    have hb := matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries (f ω x.1) 0
    simp only [matrixOperatorNorm_zero, zero_add, Matrix.zero_apply, sub_zero] at hb
    rw [show D ω ⟨x.1, hKQ x.2⟩ = f ω x.1 from
      (covariance_nested_ext_apply m (ω 0) ⟨x.1, hKQ x.2⟩).symm]
    refine hb.trans ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hi i l).trans_eq ?_)
    simp [pow_two, mul_assoc]
  have hnon (ω : ℤ → ShellField d) : 0 ≤ ∫ y in S, matrixOperatorNorm (f ω y) :=
    integral_nonneg fun _ ↦ matrixOperatorNorm_nonneg _
  have hlin (ω : ℤ → ShellField d) :
      ENNReal.ofReal (∫ y in S, matrixOperatorNorm (f ω y)) =
        ∫⁻ y in S, ENNReal.ofReal (matrixOperatorNorm (f ω y)) := by
    exact ofReal_integral_eq_lintegral_ofReal (hn ω)
      (ae_of_all _ fun _ ↦ matrixOperatorNorm_nonneg _)
  have hc₀ : 0 ≤ (d : ℝ) ^ 2 * C := by positivity
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ 2 * C) *
        (∫⁻ y in S, ENNReal.ofReal (matrixOperatorNorm (f ω y))) ∂μ := by
      apply lintegral_mono
      intro ω
      change (⨆ x : K, ENNReal.ofReal (matrixOperatorNorm (D ω ⟨x.1, hKQ x.2⟩))) ≤
        ENNReal.ofReal ((d : ℝ) ^ 2 * C) *
          (∫⁻ y in S, ENNReal.ofReal (matrixOperatorNorm (f ω y)))
      rw [← hlin, ← ENNReal.ofReal_mul hc₀]
      exact iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hdom ω x)
    _ = ENNReal.ofReal ((d : ℝ) ^ 2 * C) *
        (∫⁻ y in S, ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (f ω y)) ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_lintegral_swap (μ := μ) (ν := volume.restrict S)
        (ENNReal.continuous_ofReal.measurable.comp (covariance_continuous_norm.measurable.comp hmf)).aemeasurable
    _ ≤ _ := by
      gcongr
      have hb : ∀ᵐ y ∂volume.restrict S,
          (∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (f ω y)) ∂μ) ≤ B := by
        filter_upwards [ae_restrict_mem hS] with y hy
        have h (ω : ℤ → ShellField d) : f ω y = covariance_nested_on m (ω 0) ⟨y, hsQ hy⟩ :=
          covariance_nested_ext_apply m (ω 0) ⟨y, hsQ hy⟩
        simp_rw [h]
        exact hbound ⟨y, hsQ hy⟩ hy
      simpa only [lintegral_const, Measure.restrict_apply_univ, Set.univ_inter, mul_comm B]
        using lintegral_mono_ae hb

/-- Lemma 4.3 (compact increments). Nested unit-shell solutions have a geometric pointwise `L²`
error, and the expected compact supremum of successive errors has the same decay. -/
theorem one_shell_compact_increments :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ (m N : ℤ) (_hm : 0 ≤ m) (hmN : m ≤ N)
        (x : cube (0 : Vec d) m), ‖x.1‖ ≤ (3 : ℝ) ^ m / 4 →
        let D (ω : ℤ → ShellField d) := matrixOperatorNorm
          (oneShellTensorAt 0 N (ω 0) ⟨x.1, covariance_shell_nested_center hmN x.2⟩ -
            oneShellTensorAt 0 m (ω 0) x)
        MemLp D 2 M.P.toMeasure ∧
          eLpNorm D 2 M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2))) ∧
      ∀ K : Set (Vec d), IsCompact K →
        ∀ᶠ m : ℕ in atTop, ∀ hKQ : K ⊆ cube (0 : Vec d) (m : ℤ),
          (∫⁻ ω : ℤ → ShellField d, ⨆ x : K, ENNReal.ofReal (matrixOperatorNorm
            (oneShellTensorAt 0 ((m : ℤ) + 1) (ω 0)
                ⟨x.1, covariance_shell_nested_center (by omega) (hKQ x.2)⟩ -
              oneShellTensorAt 0 (m : ℤ) (ω 0) ⟨x.1, hKQ x.2⟩)) ∂M.P.toMeasure) ≤
            volume (K + euclideanBall 0 1) *
              ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) := by
  obtain ⟨B, hB, hNested⟩ := eLpNorm_one_shell_tensor_nested_sub_le (d := d)
  obtain ⟨A, hA, hmean⟩ := exists_abs_le_integral_of_weaklyHarmonicOn d
  let C₀ := B * Real.sqrt 2
  let C₁ := (d : ℝ) ^ 2 * A
  have hc₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hc₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hp (m : ℤ) : 0 ≤ (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2) := by positivity
  refine ⟨C₀ + C₁ * C₀, by positivity, ?_⟩
  intro γ cstar M hM hR
  have hpoint (m N : ℤ) (hm : 0 ≤ m) (hmN : m ≤ N)
      (x : cube (0 : Vec d) m) (hx : ‖x.1‖ ≤ (3 : ℝ) ^ m / 4) :=
    hNested γ cstar M hM hR 0 m 0 hm x
      (mem_cube_and_margin_of_norm_le 0 x.1 m (by simpa only [sub_zero] using hx)).2
      N (covariance_shell_nested_center hmN) 2 (by norm_num)
  constructor
  · intro m N hm hmN x hx D
    have hh : eLpNorm D 2 M.P.toMeasure ≤ ENNReal.ofReal (C₀ * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) :=
      by simpa only [D, C₀, ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, sub_zero]
        using (hpoint m N hm hmN x hx).2
    exact ⟨hh.trans_lt ENNReal.ofReal_lt_top,
      hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hc₁ hc₀.le)) (hp m)))⟩
  · intro K hK
    have hcpt := hK.add (isCompact_euclideanClosedBall (0 : Vec d) (by norm_num : (0 : ℝ) ≤ 1))
    filter_upwards [eventually_norm_le_cube_quarter_radius hcpt.isBounded] with m hm hKQ
    have hb (y : cube (0 : Vec d) (m : ℤ)) (hy : y.1 ∈ K + euclideanBall 0 1) :=
      hpoint m ((m : ℤ) + 1) (Int.natCast_nonneg m) (by omega) y (hm y.1
        (add_subset_add_left (by simpa only [abs_one] using
          euclideanBall_subset_euclideanClosedBall_abs (0 : Vec d) (1 : ℝ)) hy))
    have hEst := covariance_nested_unit_sup A hA hmean M (m : ℤ) hK hm
      (B := ENNReal.ofReal (C₀ * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2))) (by
        intro y hy
        let F (ω : ℤ → ShellField d) := matrixOperatorNorm
          (covariance_nested_on (m : ℤ) (ω 0) y)
        have hN : eLpNorm F 2 M.P.toMeasure ≤
            ENNReal.ofReal (C₀ * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) := by
          simpa only [F, covariance_nested_on, C₀, ENNReal.ofReal_ofNat,
            Int.cast_natCast, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, sub_zero] using (hb y hy).2
        have hF : MemLp F 2 M.P.toMeasure := hN.trans_lt ENNReal.ofReal_lt_top
        have he : (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) = eLpNorm F 1 M.P.toMeasure := by
          rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
          exact lintegral_congr fun ω ↦ (Real.enorm_of_nonneg (matrixOperatorNorm_nonneg _)).symm
        exact he.trans_le ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hN))
    refine hEst.trans ?_
    have he := ENNReal.ofReal_mul hc₁ (q := C₀ * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2))
    rw [mul_left_comm, ← he, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left hc₀.le

end AZCondensed
