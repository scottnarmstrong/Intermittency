module

public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Series.ShellSeries
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import Algsuperdiff.Section3.Cutoff.Limit

/-! Measurability of the normalized gradient moment on a subcube. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_measurable_coeff (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    have heq : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
        Cutoff.coefficientCutoff ν m := by
      funext ω
      exact dite_eq_left ω.property
    rw [heq]
    exact Cutoff.measurable_coefficientCutoff ν m
  · have heq : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField ν m) =
        fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) := by
      funext ω
      exact dite_eq_right ω.property
    rw [heq]
    exact measurable_const

private theorem shellB_norm_measurable {Ω : Type*} [MeasurableSpace Ω]
    {W S : Set (Vec d)} (hS : S ⊆ W)
    (F : Ω → Vec d → Vec d) (G : Ω → HilbertVectorL2 W)
    (hG : StronglyMeasurable G) (hF : ∀ ω, MemVectorL2 W (F ω))
    (hFG : ∀ ω, (fun x ↦ HilbertVec.ofVec (F ω x)) =ᵐ[volumeMeasureOn W] G ω) :
    Measurable (fun ω ↦ vectorNormalizedL2On S (F ω)) := by
  have hle : volumeMeasureOn S ≤ (1 : ℝ≥0∞) • volumeMeasureOn W := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hS
  let R : HilbertVectorL2 W →L[ℝ] HilbertVectorL2 S := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  have hnorm : Measurable (fun ω ↦ ‖R (G ω)‖ / Real.sqrt ((volume S).toReal)) :=
    ((R.continuous.comp_stronglyMeasurable hG).norm.measurable).div_const _
  convert hnorm using 1
  funext ω
  rw [vectorNormalizedL2On_eq_toReal_eLpNorm_div ((hF ω).mono_measure (Measure.restrict_mono_set _ hS)),
    Lp.norm_def]
  congr 2
  apply eLpNorm_congr_ae
  exact ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hS)).ae_eq
    (hFG ω)).trans (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (G ω)).symm

private theorem shellB_gradient_ae {W : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn W)]
    (η : Vec d) (u : ZeroTraceSobolev W) :
    (fun x ↦ HilbertVec.ofVec (η + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) x))
      =ᵐ[volumeMeasureOn W]
      (Lp.const 2 (volumeMeasureOn W) (HilbertVec.ofVec η) + ZeroTraceSobolev.gradient u :
        HilbertVectorL2 W) := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 (volumeMeasureOn W) (HilbertVec.ofVec η))
      (ZeroTraceSobolev.gradient u),
    Lp.coeFn_const (p := 2) (μ := volumeMeasureOn W) (HilbertVec.ofVec η),
    coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)] with x hx hc hg
  rw [hx, Pi.add_apply, hc]
  change HilbertVec.ofVecL d (η + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) x) = _
  rw [map_add, hg]
  rfl

/-- The zero-trace Dirichlet correction depends measurably on a measurable slope. -/
theorem stronglyMeasurable_cutoffCorrection [NeZero d]
    {W : Set (Vec d)} (hW : IsOpen W ∧ Bornology.IsBounded W) (M : ABKModel d) (m : ℤ)
    (η : (ℤ → ShellField d) → Vec d) (hη : Measurable η) :
    StronglyMeasurable (fun ω ↦ solutionZeroTrace W hW (fun x ↦ coeffField M.nu m ω x)
      (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) (η ω) 0) := by
  let a : (ℤ → ShellField d) → CoeffField d := fun ω x ↦ coeffField M.nu m ω x
  have ha (ω : ℤ → ShellField d) : IsUniformlyElliptic W (a ω) :=
    coeffField_isUniformlyElliptic M.nu_pos m ω hW.2
  have hfield := (Model.shell_series_ae M).2
  have hc (ω : ℤ → ShellField d) : Continuous (a ω) := (hfield ω m).1
  have hs (ω : ℤ → ShellField d) (x : Vec d) :
      symmPart (a ω x) = M.nu • (1 : Mat d) := (hfield ω m).2 x
  have ham (x : Vec d) : Measurable (fun ω ↦ a ω x) := by
    apply measurable_matrix_of_entries
    intro i j
    exact (measurable_apply_entry x i j).comp (shellB_measurable_coeff M.nu m)
  exact Model.stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos hW a hc hs
    (fun x _ ↦ ham x) ha η hη

/-- The subdomain gradient norm of the Dirichlet solution is a measurable
function of the coefficient field and measurable boundary slope. -/
theorem measurable_harmonicCubeGrad_norm (M : ABKModel d) (z : Vec d) (m : ℤ)
    (S : Set (Vec d)) (hS : S ⊆ cube z m)
    (η : (ℤ → ShellField d) → Vec d) (hη : Measurable η) :
    Measurable (fun ω ↦ vectorNormalizedL2On S (harmonicCubeGrad M z m ω (η ω))) := by
  let : NeZero d := neZero_of_model M
  let W := cube z m
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have : IsFiniteMeasure (volumeMeasureOn W) := isFiniteMeasure_restrict.2 hW.2.measure_lt_top.ne
  let a := coeffField (d := d) M.nu m
  let ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic M.nu_pos m ω hW.2
  let u (ω : ℤ → ShellField d) := solutionZeroTrace W hW (a ω) (ha ω) (η ω) 0
  have hu : StronglyMeasurable u := stronglyMeasurable_cutoffCorrection hW M m η hη
  let G (ω : ℤ → ShellField d) : HilbertVectorL2 W :=
    Lp.const 2 (volumeMeasureOn W) (HilbertVec.ofVec (η ω)) + ZeroTraceSobolev.gradient (u ω)
  have hG : StronglyMeasurable G :=
    (((Lp.constL 2 (volumeMeasureOn W) ℝ).continuous.comp
      (HilbertVec.continuousLinearEquivVec d).symm.continuous).comp_stronglyMeasurable
        hη.stronglyMeasurable).add (ZeroTraceSobolev.gradient.continuous.comp_stronglyMeasurable hu)
  apply shellB_norm_measurable hS _ G hG
  · intro ω
    change MemVectorL2 W (fun x ↦ η ω + hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (u ω)) x)
    exact (memVectorL2_const (U := W) (η ω)).add (Lp.memLp _)
  · intro ω
    exact shellB_gradient_ae (η ω) (u ω)

end AZCondensed.Local
