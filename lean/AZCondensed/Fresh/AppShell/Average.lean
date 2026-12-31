module

public import AZCondensed.Fresh.AppShell.ValueMoments
public import Homogenization.CoarseGraining.Definitions
import AZCondensed.Slopes.BandRowA.DeletionMoments
import AZCondensed.Fresh.AppShell.NormMoment
import AZCondensed.Local.Response.GradientRepresentative
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Spatial averages of single-shell responses and their moment bound. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Pointwise Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem measurable_one_shell_tensor_average (z : Vec d) (m : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUQ : U ⊆ cube z m) :
    Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor z m j)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  exact measurable_const.mul (continuous_one_shell_column_integral z m hU hUQ i k).measurable

omit [NeZero d] in
private theorem shell_interior_measurable_representative (z : Vec d) (m : ℤ) {U : Set (Vec d)}
    (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube z m)
    (hx : ∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)) :
    ∃ V : Set (Vec d), MeasurableSet V ∧ V =ᵐ[volume] U ∧ V ⊆ cube z m ∧
      ∀ x ∈ V, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a) := by
  let S := ⋂ a ∈ frontier (cube z m), {x : Vec d | (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)}
  have hS : IsClosed S := by
    refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
    exact (toEuc.continuous.comp (continuous_id.sub continuous_const)).norm
  have hUS : U ⊆ S := fun x h ↦ mem_iInter.2 fun a ↦ mem_iInter.2 fun ha ↦ hx x h a ha
  let V := (toMeasurable volume U ∩ cube z m) ∩ S
  have hV : U ⊆ V := fun x h ↦ ⟨⟨subset_toMeasurable _ _ h, hUQ h⟩, hUS h⟩
  refine ⟨V, ((measurableSet_toMeasurable _ _).inter (Model.cube_isDomain z m).1.measurableSet).inter
    hS.measurableSet, ?_, fun _ h ↦ h.1.2, fun _ h a ha ↦ (mem_iInter.1 (mem_iInter.1 h.2 a)) ha⟩
  filter_upwards [hU.toMeasurable_ae_eq] with x hx
  exact propext ⟨fun h ↦ hx.mp h.1.1, fun h ↦ hV h⟩

private noncomputable def shellEntryL2 (z : Vec d) (m : ℤ) (i l : Fin d) (j : ShellField d) :
    ScalarL2 (cube z m) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).compLpL 2
    (volumeMeasureOn (cube z m)))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single l 1))))

private theorem shellEntryL2_ae (z : Vec d) (m : ℤ) (i l : Fin d) (j : ShellField d) :
    (shellEntryL2 z m i l j : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)]
      fun y ↦ oneShellTensor z m j y i l := ContinuousLinearMap.coeFn_compLpL _ _

private theorem shellEntryL2_stronglyMeasurable (z : Vec d) (m : ℤ) (i l : Fin d) :
    StronglyMeasurable (shellEntryL2 z m i l) := by
  have hF : Continuous (shellEntryL2 z m i l) := (ContinuousLinearMap.continuous _).comp
    (hilbertVectorL2ToVectorL2.continuous.comp (continuous_one_shell_gradient z m (Pi.single l 1)))
  borelize (ScalarL2 (cube z m) : Type)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (ScalarL2 (cube z m)) := Lp.SecondCountableTopology
  exact hF.measurable.stronglyMeasurable

private theorem measurable_shell_entry_on_cube (z : Vec d) (m : ℤ) (i l : Fin d) :
    Measurable (fun p : ShellField d × cube z m ↦ oneShellTensorAt z m p.1 p.2 i l) := by
  let Q := cube z m
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  have hQ : IsOpen Q := (Model.cube_isDomain z m).1
  have h (p : ShellField d × Q) : oneShellTensorAt z m p.1 p.2 i l =
      shrinkingAverageLimit (shellEntryL2 z m i l p.1) p.2.1 :=
    AZCondensed.Local.Response.shrinkingAverageLimit_congr_ae_on hQ p.2.2 (shellEntryL2_ae z m i l p.1).symm
  rw [funext h]
  exact AZCondensed.Local.Response.measurable_shrinkingAverageLimit_L2 hQ _ (shellEntryL2_stronglyMeasurable z m i l)

private theorem shell_probability_average_eq (z : Vec d) (m : ℤ) (j : ShellField d)
    {V : Set (Vec d)} (hV : MeasurableSet V) (hVQ : V ⊆ cube z m) (i l : Fin d) :
    volumeAverageMat V (oneShellTensor z m j) i l =
      ∫ y : V, oneShellTensorAt z m j ⟨y.1, hVQ y.2⟩ i l ∂((volume V)⁻¹ • Measure.comap Subtype.val volume) := by
  let τ : Measure V := Measure.comap Subtype.val volume
  have heq : (fun y : V ↦ oneShellTensorAt z m j ⟨y.1, hVQ y.2⟩ i l) =ᵐ[τ]
      (fun y : V ↦ oneShellTensor z m j y.1 i l) := by
    have H := (ae_restrict_iff_subtype hV).1 (ae_restrict_of_ae_restrict_of_subset hVQ
      (one_shell_tensor_at_continuous_ae_eq z m j).2)
    filter_upwards [H] with y hy
    exact congrFun (congrFun (hy (hVQ y.2)) i) l
  rw [integral_smul_measure, ENNReal.toReal_inv, integral_congr_ae heq]
  exact congrArg ((volume V).toReal⁻¹ * ·) (integral_subtype_comap hV
    (fun y ↦ oneShellTensor z m j y i l)).symm

omit [NeZero d] in
private theorem shell_sampling_isProbabilityMeasure {V : Set (Vec d)} (hV : MeasurableSet V)
    (hV0 : volume V ≠ 0) (hVfin : volume V ≠ ⊤) :
    IsProbabilityMeasure ((volume V)⁻¹ • Measure.comap (Subtype.val : V → Vec d) volume) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply hV, Set.image_univ,
    Subtype.range_coe, ENNReal.inv_mul_cancel hV0 hVfin]

private theorem shell_entry_sample_norm (z : Vec d) (m k : ℤ) (M : ABKModel d)
    (x : cube z m) (q : ℝ) (i l : Fin d) :
    eLpNorm (fun w : ℤ → ShellField d ↦ oneShellTensorAt z m (w k) x i l) (ENNReal.ofReal q) M.P.toMeasure ≤
      eLpNorm (fun w : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z m (w k) x))
        (ENNReal.ofReal q) M.P.toMeasure := by
  have hm : Measurable (fun w : ℤ → ShellField d ↦ oneShellTensorAt z m (w k) x i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp
      ((measurable_one_shell_tensor_at z m x).comp (ShellField.measurable_shellCoordinate k)))
  refine eLpNorm_mono_real hm.aestronglyMeasurable fun w ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_entry_le_matrixOperatorNorm (oneShellTensorAt z m (w k) x) i l

private theorem measurable_shell_entry_readout (z : Vec d) (m k : ℤ) {V : Set (Vec d)}
    (hVQ : V ⊆ cube z m) (i l : Fin d) :
    Measurable (fun p : (ℤ → ShellField d) × V ↦ oneShellTensorAt z m (p.1 k) ⟨p.2.1, hVQ p.2.2⟩ i l) := by
  let e (y : V) : cube z m := ⟨y.1, hVQ y.2⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk
  let E : (ℤ → ShellField d) × V → ShellField d × cube z m := Prod.map (fun w ↦ w k) e
  have hE : Measurable E := (ShellField.measurable_shellCoordinate k).prodMap he
  let f (p : ShellField d × cube z m) := oneShellTensorAt z m p.1 p.2 i l
  have hf : Measurable f := measurable_shell_entry_on_cube z m i l
  have h : Measurable (f ∘ E) := hf.comp hE
  have hEq : (fun p : (ℤ → ShellField d) × V ↦ oneShellTensorAt z m (p.1 k) ⟨p.2.1, hVQ p.2.2⟩ i l) = f ∘ E := rfl
  exact hEq ▸ h

private theorem shell_point_average_entry_moment (z : Vec d) (m k : ℤ) (M : ABKModel d)
    {V : Set (Vec d)} (hVQ : V ⊆ cube z m) (ν : Measure V) [IsProbabilityMeasure ν]
    (q : ℝ) (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ y : V, eLpNorm (fun w : ℤ → ShellField d ↦ matrixOperatorNorm
      (oneShellTensorAt z m (w k) ⟨y.1, hVQ y.2⟩)) (ENNReal.ofReal q) M.P.toMeasure ≤ B)
    (i l : Fin d) : eLpNorm (fun w : ℤ → ShellField d ↦ ∫ y : V,
      oneShellTensorAt z m (w k) ⟨y.1, hVQ y.2⟩ i l ∂ν)
      (ENNReal.ofReal q) M.P.toMeasure ≤ B := by
  let T (p : (ℤ → ShellField d) × V) := oneShellTensorAt z m (p.1 k) ⟨p.2.1, hVQ p.2.2⟩ i l
  have hT : Measurable T := measurable_shell_entry_readout z m k hVQ i l
  have hTq (y : V) : eLpNorm (fun w ↦ T (w, y)) (ENNReal.ofReal q) M.P.toMeasure ≤ B :=
    (shell_entry_sample_norm z m k M ⟨y.1, hVQ y.2⟩ q i l).trans (hB y)
  exact AZCondensed.Slopes.eLpNorm_spatial_average_le (Ω := ℤ → ShellField d) (X := V) (E := ℝ)
    M.P.toMeasure ν T hT hq hTq

private theorem shell_average_entry_moment_transfer (z : Vec d) (m k : ℤ) (M : ABKModel d)
    {V : Set (Vec d)} (hV : MeasurableSet V) (hVQ : V ⊆ cube z m) (hV0 : volume V ≠ 0)
    (q : ℝ) (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ y : V, eLpNorm (fun w : ℤ → ShellField d ↦ matrixOperatorNorm
      (oneShellTensorAt z m (w k) ⟨y.1, hVQ y.2⟩)) (ENNReal.ofReal q) M.P.toMeasure ≤ B)
    (i l : Fin d) : eLpNorm (fun w : ℤ → ShellField d ↦ volumeAverageMat V (oneShellTensor z m (w k)) i l)
      (ENNReal.ofReal q) M.P.toMeasure ≤ B := by
  have hVfin : volume V ≠ ⊤ := ((measure_mono hVQ).trans_lt
    (Model.cube_isDomain z m).2.1.measure_lt_top).ne
  let ν : Measure V := (volume V)⁻¹ • Measure.comap Subtype.val volume
  let : IsProbabilityMeasure ν := shell_sampling_isProbabilityMeasure hV hV0 hVfin
  have H := shell_point_average_entry_moment z m k M hVQ ν q hq hB i l
  have he (w : ℤ → ShellField d) : volumeAverageMat V (oneShellTensor z m (w k)) i l =
      ∫ y : V, oneShellTensorAt z m (w k) ⟨y.1, hVQ y.2⟩ i l ∂ν :=
    shell_probability_average_eq z m (w k) hV hVQ i l
  exact (eLpNorm_congr_ae (p := ENNReal.ofReal q) (μ := M.P.toMeasure) (.of_forall he)).trans_le H

/-- The spatial average over an interior set preserves the unit-shell value bound. -/
theorem one_shell_tensor_volume_average_moment :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    ∀ (U : Set (Vec d)), NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - y)) →
    ∀ q : ℝ, 1 ≤ q →
    let X := fun w : ℤ → ShellField d ↦ volumeAverageMat U (oneShellTensor z m (w k))
    Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor z m j)) ∧
      eLpNorm (fun w ↦ matrixOperatorNorm (X w)) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k)) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_one_shell_tensor_le (d := d)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, mul_pos (pow_pos hd _) hC, ?_⟩
  intro γ cstar M hM hR z m k hkm U hU hUQ hvol hx q hq X
  obtain ⟨V, hV, hVU, hVQ, hVx⟩ := shell_interior_measurable_representative z m hU hUQ hx
  have hUV := Measure.restrict_congr_set hVU.symm
  have hvol' : volume U = volume V := measure_congr hVU.symm
  have hV0 : volume V ≠ 0 := (hvol' ▸ hvol).ne'
  have havg (j : ShellField d) : volumeAverageMat U (oneShellTensor z m j) =
      volumeAverageMat V (oneShellTensor z m j) := by
    ext i l
    change (volume U).toReal⁻¹ * (∫ y in U, oneShellTensor z m j y i l) =
      (volume V).toReal⁻¹ * (∫ y in V, oneShellTensor z m j y i l)
    rw [hvol', hUV]
  have hUm : Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor z m j)) := by
    simpa only [havg] using measurable_one_shell_tensor_average z m hV hVQ
  refine ⟨hUm, ?_⟩
  have hp : 1 ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  obtain ⟨_, hBound⟩ := shell_matrix_operator_moment_of_entries (μ := M.P.toMeasure) (T := X) hp
    (hUm.comp (ShellField.measurable_shellCoordinate k))
    (B := C * Real.sqrt q * (3 : ℝ) ^ (γ * k)) (fun i l ↦ by
      have hN := shell_average_entry_moment_transfer z m k M hV hVQ hV0 q hq
        (fun y ↦ (h γ cstar M hM hR z m k hkm ⟨y.1, hVQ y.2⟩ (hVx y.1 y.2) q hq).2) i l
      have hN' : eLpNorm (fun w ↦ X w i l) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k)) := by
        simpa only [X, havg] using hN
      exact ⟨hN'.trans_lt ENNReal.ofReal_lt_top, hN'⟩)
  exact hBound.trans_eq (by congr 1; ring)

end AZCondensed
