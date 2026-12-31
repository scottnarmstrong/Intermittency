module

public import IntermittentField.Exponents.Joining.Chain.Event
public import IntermittentField.Exponents.Replacement.Setup
public import IntermittentField.Frozen.Defs.energyTensor
public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Diff.Moments.Copy
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.MatrixOperatorNormP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Joining.Window.Pair
import IntermittentField.Exponents.Joining.WindowB.Agree
import IntermittentField.Exponents.Replacement.Bilinear.Final
import QuenchedIntermittency.Moments.Window.Spatial.Det
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import ScalarMultifractal.Dimension.Local.Setting.Objects
import ScalarMultifractal.One.Pair.TraceLimit
import ScalarMultifractal.Thin.Block.Locality

/-! # The trace of a cube and the trace of the annulus around it (Section 14.2, Step 2a)

Source: `sections/14b-one.tex:281-285`, (e.dif0.copy). At positive viscosity `τ_ν` is the measure
`viscousMeasure M ω none` on `D = □_0`. For `x + □_{i+2} ⊆ D`, `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ (x + □_i))`
and the variable `Z_0` of the cubes of the annulus `𝒜_0`, almost surely
`τ_ν(x + □_i) ≤ C Z_0⁴ E[τ_ν(𝒜_0) | 𝒢]`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root IntermittentField QuenchedIntermittency.Moments
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Dimension.Local
open Algsuperdiff.Section4.Provider.ExcessDecay (grad_ae_eq_of_toFun_ae_eq)
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ} [NeZero d]

/-- The trace of a set in `D` is measurable in the shells. -/
theorem measurable_viscousMeasure (M : ABKModel d) {E : Set (Vec d)} (hE : MeasurableSet E)
    (hED : E ⊆ cube 0 0) : Measurable[completedSigma M] fun ω ↦ viscousMeasure M ω none E := by
  have hW := (Thin.Block.measurable_windowEnergyTensor_sigmaLE M 0 0 hED subset_rfl).mono
    (sigmaLE_le_completedSigma M _ _) le_rfl
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  simp only [Pair.viscousMeasure_none_eq_trace M _ hE hED, ← windowEnergyTensor_zero]
  refine (Measurable.ennreal_ofReal ?_).const_mul _
  exact Finset.measurable_fun_sum _ fun a _ ↦
    (measurable_pi_apply a).comp ((measurable_pi_apply a).comp hW)

/-- The mass of a cube of `D` for one direction is measurable in the shells. -/
theorem measurable_slopeViscousMeasure_cube (M : ABKModel d) (ξ : Vec d) {q : Vec d} {k : ℤ}
    (hQ : cube q k ⊆ cube 0 0) :
    Measurable[completedSigma M] fun ω ↦ slopeViscousMeasure M ω ξ (cube q k) := by
  have hW := (Thin.Block.measurable_windowEnergyTensor_sigmaLE M 0 0 hQ subset_rfl).mono
    (sigmaLE_le_completedSigma M _ _) le_rfl
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  simp only [slopeViscousMeasure_cube M _ ξ hQ]
  refine (Measurable.const_mul ?_ _).ennreal_ofReal
  refine Finset.measurable_fun_sum _ fun i _ ↦ (Finset.measurable_fun_sum _ fun j _ ↦ ?_).const_mul _
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hW)).mul_const _

/-- **The annulus comparison** (*The intermittent field*, Lemma 11.3) for the traces of two samples
with the same field on `D` outside `x + □_i`. -/
theorem exists_viscousMeasure_annulus (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (i : ℤ) (ω η : ℤ → ShellField d),
      cube x (i + 2) ⊆ cube 0 0 →
      (∀ y ∈ (cube x i)ᶜ, coeffField M.nu 0 ω y = coeffField M.nu 0 η y) →
      viscousMeasure M ω none (cube x i) ≤ ENNReal.ofReal (C * qiresampleZ M (i - 2) 0
        (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω ^ 4) *
          viscousMeasure M η none (exreplAnnulus x i) := by
  obtain ⟨C, hC, H⟩ := exrepl_energy d hd
  refine ⟨C, hC, fun M x i ω η hsub hag ↦ ?_⟩
  set Z := qiresampleZ M (i - 2) 0 (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω
  have hZ : 0 ≤ Z := zero_le_one.trans (qiresampleZ_one_le M _ _ _ ω)
  have hU := cube_isDomain (0 : Vec d) 0
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω hU.2.1
  have hb := coeffField_isUniformlyElliptic M.nu_pos 0 η hU.2.1
  have hcub : cube x i ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset x (by lia)).trans hsub
  have hann : exreplAnnulus x i ⊆ cube 0 0 := (exreplAnnulus_subset x i).trans hsub
  rw [Pair.viscousMeasure_none_apply M ω (measurableSet_cube _ _) hcub,
    Pair.viscousMeasure_none_apply M η (isOpen_exreplAnnulus x i).measurableSet hann, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (pow_nonneg hZ 4))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the two solutions as Sobolev functions with the same boundary values
  obtain ⟨u, v, hu, hv, htr, -, hug, hvf⟩ := exjwin_pair _ _ ha hb (Pi.single a 1)
  obtain ⟨v', -, -, -, -, hvf', hvg', -⟩ := exjwin_pair _ _ hb ha (Pi.single a 1)
  have hvg := (grad_ae_eq_of_toFun_ae_eq hU.1 v v' (hvf.trans hvf'.symm)).trans hvg'
  have h := H (cube 0 0) (compare_cube_domain 0 0).1 x i hsub M.nu M.nu_pos _ _ ha
    (.of_forall (FirstOrder.osa_symmPart_coeffField M.nu 0 ω)) (.of_forall fun y hy ↦ hag y hy)
    u v hu hv htr _ (qiresample_H_skew ω (exreplCentre x i (exjIdx 0)) (i - 2) 0) _ Z
    (Annealed.sigmaBar M (i - 2)).2 fun k hk ↦ by
      obtain ⟨j, rfl⟩ := exjIdx_surj hk
      exact qiresampleZ_ge M (i - 2) 0 (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω j
  rw [integral_congr_ae (g := energyDensity M ω (Pi.single a 1)) ?_,
    integral_congr_ae (μ := volume.restrict (exreplAnnulus x i))
      (g := energyDensity M η (Pi.single a 1)) ?_] at h
  · exact h
  · exact (ae_restrict_of_ae_restrict_of_subset hann hvg).mono fun y hy ↦
      congrArg (fun q ↦ M.nu * vecNormSq q) hy
  · exact (ae_restrict_of_ae_restrict_of_subset hcub hug).mono fun y hy ↦
      congrArg (fun q ↦ M.nu * vecNormSq q) hy

/-- **(e.dif0.copy)**: almost surely `τ_ν(x + □_i) ≤ C Z_0⁴ E[τ_ν(𝒜_0) | 𝒢]`, where `𝒢` is generated
by the shells of scale above `l` and by the others outside `x + □_i`. -/
theorem exists_ae_viscousMeasure_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (i l : ℤ), cube x (i + 2) ⊆ cube 0 0 →
      ∀ᵐ ω ∂completedLaw M, viscousMeasure M ω none (cube x i) ≤
        ENNReal.ofReal (C * qiresampleZ M (i - 2) 0
          (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω ^ 4) *
        condLExp (sigmaGT M l ⊔ sigmaLE M l (cube x i)ᶜ) (completedLaw M)
          (fun η ↦ viscousMeasure M η none (exreplAnnulus x i)) ω := by
  obtain ⟨C, hC, H⟩ := exists_viscousMeasure_annulus d hd
  refine ⟨C, hC, fun M x i l hsub ↦ ?_⟩
  have hcub : cube x i ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset x (by lia)).trans hsub
  have hann : exreplAnnulus x i ⊆ cube 0 0 := (exreplAnnulus_subset x i).trans hsub
  have hm {E : Set (Vec d)} (hE : MeasurableSet E) (hED : E ⊆ cube 0 0) :
      AEMeasurable (fun ω ↦ viscousMeasure M ω none E) M.P.toMeasure :=
    (show NullMeasurable _ M.P.toMeasure from measurable_viscousMeasure M hE hED).aemeasurable
  refine ae_le_mul_condLExp_of_copy M l _ (hm (measurableSet_cube _ _) hcub)
    (((qiwinB5_borel_error M (i - 2) 0 _).pow_const 4).const_mul C).ennreal_ofReal.aemeasurable
    (hm (isOpen_exreplAnnulus x i).measurableSet hann) ?_
  filter_upwards [exjwin_coeff_agree M l (cube x i)] with q hq
  exact H M x i q.1 q.2 hsub hq

end ScalarMultifractal.One.Diff.Moments
