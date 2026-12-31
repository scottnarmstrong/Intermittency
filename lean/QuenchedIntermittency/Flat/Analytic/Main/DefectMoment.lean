module

public import QuenchedIntermittency.Flat.Analytic.Step1.Defect
public import IntermittentField.Inviscid.PreA.LocalizedError
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.PreA.Sup
import IntermittentField.Inviscid.Selection.Osc
import QuenchedIntermittency.Flat.Analytic.Step1.Bridge

/-! # The localized error and measurability of the defect in (e.flat.E) -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- ABK's localized error bounds the defect on any set of data in the unit
seminorm ball. Negating the sample in *The intermittent field*'s adjoint error gives the localized
error of the original coefficient. -/
theorem qiflatD_defect_le_localizedError (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    {S : Set (Fin d → qiLittleHolder d)} (hS : S ⊆ qiflatS1_ball d) :
    let a := coeffField ν.1 0 ω
    let s := (Annealed.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0 : ℝ)
    let hs : 0 < s := (Annealed.sigmaBar _ _).2
    let ha := coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
    qiflatS1_E S s hs a ha ≤ ivpre_E M ν (ShellField.negateSequence ω) := by
  intro a s hs ha
  let Mν := {M with nu := ν.1, nu_pos := ν.2}
  let j := SpontaneousStochasticity.Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos ⟨ω, hω⟩
  have haeq : a.toFun = (Cutoff.coefficientCutoff Mν.nu 0 j).toCoeffField := by
    funext x
    rw [show a x = coeffField ν.1 0 ω x from rfl, ivbridge_coeffField_split,
      ivbridge_cutoff_eq M M.shellPrefix.gamma_pos hω 0 x]
    exact (Cutoff.coefficientCutoff_apply _ _ _ _).symm
  have he : ivpre_E M ν (ShellField.negateSequence ω) = localizedError Mν 0 0 j := by
    change Function.extend (Subtype.val : Cutoff.CutoffSample d → Cutoff.ShellSeq d)
      (localizedError Mν 0 0) (fun _ ↦ ⊤) (Cutoff.negateCutoffSample (Cutoff.negateCutoffSample j)).val = _
    rw [Cutoff.negateCutoffSample_involutive]
    exact Subtype.val_injective.extend_apply _ _ _
  rw [he]
  refine iSup₂_le fun g hg ↦ ?_
  have hsemi : holderSeminormOn (cubeSetAt (0 : Vec d) 0) (1 / 2) (qiflatS1_field g) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply (holderSeminormOn_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).2
    intro x _ y _
    have hi (i : Fin d) : qiholder_seminorm (g i).1 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ qiholder_seminorm_nonneg (g j).1) (Finset.mem_univ i)).trans (hS hg)
    rw [← dist_eq_norm, dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, one_mul, ← dist_eq_norm]
    exact (qiholder_abs_sub_le (g i).1 _ _).trans
      ((mul_le_mul (hi i) (Real.rpow_le_rpow dist_nonneg (qiflatS1_dist_clamp_le x y) (by norm_num))
        (by positivity) zero_le_one).trans_eq (one_mul _))
  obtain ⟨u, hu, hueq⟩ := qiflatS1_exists_h10 a ha g
  obtain ⟨v, hv, hveq⟩ := qiflatS1_exists_h10 (fun _ ↦ s • (1 : Mat d))
    (const_isUniformlyElliptic hs _) g
  have h := Algsuperdiff.Section5.Provider.eLpNorm_top_sub_le_localizedError Mν 0 0 j
    (ne_top_of_le_ne_top ENNReal.one_ne_top hsemi)
    (ivpre_isDirichletSolutionAt ivpre_cube_eq_cubeSetAt u (haeq ▸ hueq))
    (ivpre_isDirichletSolutionAt ivpre_cube_eq_cubeSetAt v hveq)
  simp only [Int.cast_zero, neg_zero, zero_div, castH10_toFun, ← ivpre_cube_eq_cubeSetAt] at h
  rw [show Real.rpow 3 0 = 1 from Real.rpow_zero _, mul_one, ENNReal.ofReal_one, mul_one] at h
  rw [← ivpre_cube_eq_cubeSetAt] at hsemi
  change ENNReal.ofReal s * eLpNorm (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤ _ ≤ _
  have hh : (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ u.toFun x - v.toFun x := hu.symm.sub hv.symm
  rw [eLpNorm_congr_ae hh]
  exact h.trans ((mul_le_mul_right hsemi _).trans_eq (mul_one _))

/-- The defect is measurable for any countable test set, in particular the
countable dense tests of (e.flat.E). -/
theorem qiflatD_measurable_defect (ν : {v : ℝ // 0 < v}) {s : ℝ} (hs : 0 < s)
    (S : Set (Fin d → qiLittleHolder d)) (hS : S.Countable) :
    Measurable fun ω : ℤ → ShellField d ↦ qiflatS1_E S s hs (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) := by
  let : Countable S := hS.to_subtype
  let D := cube (0 : Vec d) 0
  have hD := cube_isDomain (0 : Vec d) 0
  let μ := volume.restrict D
  have hnorm : Measurable (fun z : Lp ℝ 2 μ ↦ eLpNorm z ⊤ μ) :=
    (lowerSemicontinuous_iff_isClosed_preimage.2 (ivselA_isClosed_linf μ)).measurable
  simp only [qiflatS1_E, ← iSup_subtype'' S]
  apply Measurable.iSup
  intro g
  apply Measurable.const_mul
  let a := fun ω : ℤ → ShellField d ↦ (coeffField ν.1 0 ω).toFun
  let G := l2OnUnitCube (qiflatS1_field g.1)
  let f ω := ZeroTraceSobolev.toL2 (solutionZeroTrace D hD (a ω)
    (coeffField_isUniformlyElliptic ν.2 0 ω hD.2.1) 0 G)
  let v := ZeroTraceSobolev.toL2 (solutionZeroTrace D hD (fun _ ↦ s • (1 : Mat d))
    (const_isUniformlyElliptic hs D) 0 G)
  have hw := stronglyMeasurable_solutionZeroTrace (A := a) ν.2 hD
    (fun ω i j ↦ (continuous_coeffField ν.1 0 ω).matrix_elem i j)
    (coeffField_add_swap ν.1 0)
    (fun x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField ν.1 0))
    (fun ω ↦ coeffField_isUniformlyElliptic ν.2 0 ω hD.2.1) 0 G
  have hf : StronglyMeasurable f := ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw
  have he (ω : ℤ → ShellField d) : eLpNorm (↑(f ω - v) : Vec d → ℝ) ⊤ μ =
      eLpNorm (fun x ↦ qiflatS1_sol (a ω) (coeffField_isUniformlyElliptic ν.2 0 ω hD.2.1) g.1 x -
        qiflatS1_lap s hs g.1 x) ⊤ μ := by
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (f ω) v] with x hx
    simpa only [qiflatS1_lap, qiflatS1_sol, TwoLevel.solutionFun, vecDot_zero_left, zero_add, Pi.sub_apply, f, v, G] using hx
  exact (funext he) ▸ hnorm.comp (hf.sub (stronglyMeasurable_const (b := v))).measurable

end QuenchedIntermittency.Flat
