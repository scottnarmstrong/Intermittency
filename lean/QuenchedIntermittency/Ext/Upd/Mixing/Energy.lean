module

public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Ext.Upd.Mixing.Recurrence
import QuenchedIntermittency.Frozen.flat_zone_prob_le
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Second.Step
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Zero.Comparison.Energy
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Inviscid.Scaling.Cells
import IntermittentField.Inviscid.Cells.Struct
import IntermittentField.Zero.Dissipation.Algebra
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Positive energy in every direction along arbitrary deterministic outer scales tending to infinity. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open SpontaneousStochasticity AnomalousScaling.Fresh.Vector
open scoped ENNReal Pointwise

namespace QuenchedIntermittency

variable {d : ℕ}

private def allUnitEnergyGE (t : ℝ) : Set (Mat d) :=
  {A | ∀ ξ : Vec d, vecNorm ξ = 1 → t ≤ vecDot ξ (matVecMul A ξ)}

private theorem measurableSet_allUnitEnergyGE (t : ℝ) : MeasurableSet (allUnitEnergyGE (d := d) t) := by
  let U := {ξ : Vec d // vecNorm ξ = 1}
  have heq : allUnitEnergyGE (d := d) t = ⋂ ξ : U, {A | t ≤ vecDot ξ.1 (matVecMul A ξ.1)} := by
    ext A
    exact ⟨fun h ↦ mem_iInter.2 fun ξ ↦ h ξ.1 ξ.2, fun h ξ hξ ↦ mem_iInter.1 h ⟨ξ, hξ⟩⟩
  rw [heq]
  refine (isClosed_iInter fun ξ ↦ isClosed_le continuous_const ?_).measurableSet
  simp only [vecDot, matVecMul]
  fun_prop

private theorem exists_uniform_energy [NeZero d] {A : Mat d}
    (hA : ∀ ξ : Vec d, vecNorm ξ = 1 → 0 < vecDot ξ (matVecMul A ξ)) :
    ∃ b : ℝ, 0 < b ∧ A ∈ allUnitEnergyGE b := by
  let U : Set (Vec d) := {ξ | vecNorm ξ = 1}
  have hUclosed : IsClosed U := isClosed_eq continuous_euclideanVecNorm continuous_const
  have hU : IsCompact U := (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset hUclosed (by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_vecNorm ξ).trans (le_of_eq hξ))
  let a : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hne : U.Nonempty := ⟨Pi.single a 1, extwo_vecNorm_single a⟩
  have hcont : Continuous fun ξ : Vec d ↦ vecDot ξ (matVecMul A ξ) := by
    simp only [vecDot, matVecMul]
    fun_prop
  obtain ⟨ξ, hξ, hmin⟩ := hU.exists_isMinOn hne hcont.continuousOn
  exact ⟨_, hA ξ hξ, fun _ hy ↦ hmin hy⟩

private theorem exists_energy_gap [NeZero d] (M : ABKModel d)
    (Y : (ℤ → ShellField d) → Mat d) (hY : Measurable Y)
    {B : Set (ℤ → ShellField d)} (hB : M.P.toMeasure B < 1)
    (hpos : ∀ᵐ ω ∂M.P.toMeasure, ω ∉ B →
      ∀ ξ : Vec d, vecNorm ξ = 1 → 0 < vecDot ξ (matVecMul (Y ω) ξ)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      0 < M.P.toMeasure.real (Y ⁻¹' allUnitEnergyGE (2 * η)) := by
  let η (j : ℕ) := (1 : ℝ) / ((j : ℝ) + 1)
  let F (j : ℕ) := Y ⁻¹' allUnitEnergyGE (2 * η j)
  have hc : ∀ j, MeasurableSet (F j) := fun j ↦ hY (measurableSet_allUnitEnergyGE (2 * η j))
  have hs : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ (⋃ j, F j) ∪ B := by
    filter_upwards [hpos] with ω hω
    by_cases hw : ω ∈ B
    · exact Or.inr hw
    · obtain ⟨b, hb, hmin⟩ := exists_uniform_energy (hω hw)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < b / 2 by positivity)
      refine Or.inl (mem_iUnion.2 ⟨j, fun ξ hξ ↦ ?_⟩)
      change η j < b / 2 at hj
      exact (show 2 * η j ≤ b by linarith).trans (hmin ξ hξ)
  have hp : ∃ j, M.P.toMeasure (F j) ≠ 0 := by
    by_contra! h
    have hu : M.P.toMeasure (⋃ j, F j) = 0 := measure_iUnion_null h
    have ht := ae_iff.1 hs
    have hcover := measure_union_le (μ := M.P.toMeasure) ((⋃ j, F j) ∪ B) (((⋃ j, F j) ∪ B)ᶜ)
    rw [union_compl_self, measure_univ, show M.P.toMeasure (((⋃ j, F j) ∪ B)ᶜ) = 0 from ht,
      add_zero] at hcover
    exact hB.not_ge (hcover.trans ((measure_union_le _ _).trans_eq (by rw [hu, zero_add])))
  obtain ⟨j, hj⟩ := hp
  refine ⟨η j, by dsimp [η]; positivity, ?_, ?_⟩
  · exact div_le_one (by positivity) |>.2 (by simp)
  · exact lt_of_le_of_ne measureReal_nonneg (fun h ↦
      hj ((measureReal_eq_zero_iff (measure_ne_top M.P.toMeasure _)).1 h.symm))

private theorem tendsto_viscosity_atTop {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    {m : ℕ → ℤ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun j ↦ ivscale_viscosity γ (m j) ⟨ν, hν⟩) atTop
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  apply tendsto_comap_iff.2
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall fun j ↦ (ivscale_viscosity γ (m j) ⟨ν, hν⟩).2⟩
  have hm' := tendsto_intCast_atTop_atTop (R := ℝ) |>.comp hm
  have hcoef : -γ * Real.log 3 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.log_pos (by norm_num))
  have hlin := (tendsto_const_mul_atBot_of_neg hcoef).2 hm'
  have hexp := (Real.tendsto_exp_atBot.comp hlin).mul_const ν
  simp only [zero_mul] at hexp
  refine hexp.congr fun j ↦ ?_
  change Real.exp ((-γ * Real.log 3) * (m j : ℝ)) * ν = (3 : ℝ) ^ (-γ * (m j : ℝ)) * ν
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  congr 2
  ring

private theorem energy_gap_on_ninth [NeZero d] (M : ABKModel d) {γ L : ℝ} (hγ : 0 < γ)
    (hsmall : γ ≤ L / 4) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : IsEnergyMeasure M 0 μ)
    (hpositive : ∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), IsOpen V → IsConnected V → V ⊆ cube 0 0 →
      ∀ ξ : Vec d, (¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) →
        0 < vecDot ξ (matVecMul (μ ω V) ξ))
    (hbound : M.P.toMeasure {ω | ∃ ξ : Vec d, vecNorm ξ = 1 ∧
      ∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a} ≤
        ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(L / γ)))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < M.P.toMeasure.real
      ((fun ω ↦ (volume (cube (0 : Vec d) (-2))).toReal⁻¹ • μ ω (cube 0 (-2))) ⁻¹'
        allUnitEnergyGE (2 * η)) := by
  let Q : Set (Vec d) := cube 0 (-2)
  have hQ : Q ⊆ cube 0 0 := cube_sub_two_subset (0 : Vec d) (0 : ℤ)
  have hQball : Q = Metric.ball 0 ((1 / 9 : ℝ) / 2) := by
    change cube (0 : Vec d) (-2) = _
    rw [zcomp_cube_eq_ball]
    norm_num
  have hQV : 0 < (volume Q).toReal := ENNReal.toReal_pos (volume_cube_pos (0 : Vec d) (-2)).ne'
    (volume_cube_lt_top (0 : Vec d) (-2)).ne
  let B : Set (ℤ → ShellField d) := {ω | ∃ ξ : Vec d, vecNorm ξ = 1 ∧
    ∃ a : ℝ, ∀ x ∈ Q, inviscidSolution 0 ξ ω x = a}
  have hB : M.P.toMeasure B < 1 := by
    refine hbound.trans_lt (ENNReal.ofReal_lt_one.2 ?_)
    have hfrac : 4 ≤ L / γ := (le_div_iff₀ hγ).2 (by linarith only [hsmall])
    calc
      _ ≤ 2 * Real.exp 1 * Real.exp (-4) := by gcongr
      _ = 2 * Real.exp (-3) := by rw [mul_assoc, ← Real.exp_add]; norm_num
      _ < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        have h := Real.add_one_le_exp (3 : ℝ)
        linarith
  let Y : (ℤ → ShellField d) → Mat d := fun ω ↦ (volume Q).toReal⁻¹ • μ ω Q
  have hYmeas : Measurable Y := by
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    have h := hμ.2.1 Q (measurableSet_cube (0 : Vec d) (-2))
    exact (measurable_pi_iff.1 (measurable_pi_iff.1 h i) j).const_mul _
  have hQconn : IsConnected Q := by
    rw [hQball]
    exact (convex_ball (0 : Vec d) _).isConnected (Metric.nonempty_ball.2 (by norm_num))
  exact exists_energy_gap M Y hYmeas hB (by
    filter_upwards [hpositive] with ω hω hωB ξ hξ
    have hnc : ¬ ∃ a : ℝ, ∀ x ∈ Q, inviscidSolution 0 ξ ω x = a :=
      fun ha ↦ hωB ⟨ξ, hξ, ha⟩
    have hp := hω Q (cube_isDomain (0 : Vec d) (-2)).1 hQconn hQ ξ hnc
    dsimp only [Y]
    rw [smul_matVecMul, vecDot_smul_right]
    exact mul_pos (inv_pos.mpr hQV) hp)


private theorem energy_loss_le [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hcstar : 0 < cstar) (hγ : 0 < γ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hμ : IsEnergyMeasure M 0 μ)
    {η : ℝ} (hη : 0 < η) (m : ℤ) :
    let Q := cube (0 : Vec d) (-2)
    let Y := fun ω ↦ (volume Q).toReal⁻¹ • μ ω Q
    let ν := ivscale_viscosity γ m ⟨M.nu, M.nu_pos⟩
    M.P.toMeasure ((Shell.dilate γ m ⁻¹' (Y ⁻¹' allUnitEnergyGE (2 * η))) \
      ((fun ω ↦ energyTensor M m (cube 0 (m - 2)) ω) ⁻¹' allUnitEnergyGE η)) ≤
      (∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ (-2, 0) ν ω) ∂M.P.toMeasure) / ENNReal.ofReal η := by
  intro Q Y ν
  let err := zcomp_errY M 0 μ (-2, 0) ν
  let F := Y ⁻¹' allUnitEnergyGE (2 * η)
  let E := (fun ω ↦ energyTensor M m (cube 0 (m - 2)) ω) ⁻¹' allUnitEnergyGE η
  let bad := {ω | ENNReal.ofReal η ≤ ENNReal.ofReal (err ω)}
  have hQ : Q ⊆ cube 0 0 := cube_sub_two_subset (0 : Vec d) (0 : ℤ)
  have hem : Measurable err := zcomp_measurable_errY M 0 μ hμ.2.1 (-2, 0)
    (by simpa only [AnomalousScaling.TwoLevel.latticePt_zero] using hQ) ν
  have hbad : MeasurableSet bad := measurableSet_le measurable_const hem.ennreal_ofReal
  have hreg := ivbridge_regEvent_properties M hM hcstar
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hreg.1).2 hreg.2.1
  have hpres := Shell.measurePreserving_dilate (ivbridge_shellLaw M hM hcstar) m
  have hsub : (Shell.dilate γ m ⁻¹' F \ E) ≤ᵐ[M.P.toMeasure] Shell.dilate γ m ⁻¹' bad := by
    filter_upwards [hae] with ω hω hmem
    by_contra hb
    have hlt : err (Shell.dilate γ m ω) < η :=
      lt_of_not_ge (fun h ↦ hb (ENNReal.ofReal_le_ofReal h))
    have hs := ivscale_energyTensor M hM hcstar hγ hω 0 m hQ
    have hscale : (3 : ℝ) ^ m • Q = cube (0 : Vec d) (m - 2) := by
      simpa only [Q, smul_zero, show (-2 : ℤ) + m = m - 2 by omega] using
        ivcells_smul_cube (0 : Vec d) (-2) m
    rw [zero_add, hscale] at hs
    apply hmem.2
    intro ξ hξ
    have hform := zdiss_abs_vecDot_sub_le
      (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 Q
        (Shell.dilate γ m ω)) (Y (Shell.dilate γ m ω)) hξ
    have heq : matrixOperatorNorm
        (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 Q
          (Shell.dilate γ m ω) - Y (Shell.dilate γ m ω)) = err (Shell.dilate γ m ω) := by
      simp only [err, zcomp_errY, Y, Q, AnomalousScaling.TwoLevel.latticePt_zero]
    rw [heq] at hform
    have hlow : 2 * η ≤ vecDot ξ (matVecMul (Y (Shell.dilate γ m ω)) ξ) := hmem.1 ξ hξ
    change η ≤ vecDot ξ (matVecMul (energyTensor M m (cube 0 (m - 2)) ω) ξ)
    rw [hs]
    exact le_of_lt (by linarith only [(abs_le.1 hform).1, hlow, hlt])
  refine (measure_mono_ae hsub).trans ?_
  rw [hpres.measure_preimage hbad.nullMeasurableSet]
  exact meas_ge_le_lintegral_div hem.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top

/-- For sufficiently small disorder, there is a positive, direction-independent energy threshold
which is reached infinitely often along every deterministic sequence of outer scales tending to infinity. -/
theorem qmix_energy_recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γE : ℝ, 0 < γE ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γE →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ m : ℕ → ℤ, Tendsto m atTop atTop →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ᶠ j in atTop, ∀ ξ : Vec d, vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M (m j) (cube 0 (m j - 2)) ω) ξ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨c, γF, hc, hγF, HF⟩ := flat_zone_prob_le d hd cstar hcstar
  obtain ⟨γμ, hγμ, Hμ⟩ := exists_isEnergyMeasure d hd cstar hcstar
  obtain ⟨_, γP, _, hγP, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γY, hγY, HY⟩ := zcomp_tendsto_errY d hd cstar hcstar
  let L : ℝ := c * (1 / 9 : ℝ) ^ (2 + d)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min γF (min γμ (min γP (min γY (L / 4)))),
    lt_min hγF (lt_min hγμ (lt_min hγP (lt_min hγY (by positivity)))), ?_⟩
  intro γ hγ hsmall M hM hrot
  simp only [le_min_iff] at hsmall
  let Q : Set (Vec d) := cube 0 (-2)
  have hQ : Q ⊆ cube 0 0 := cube_sub_two_subset (0 : Vec d) (0 : ℤ)
  have hQball : Q = Metric.ball 0 ((1 / 9 : ℝ) / 2) := by
    change cube (0 : Vec d) (-2) = _
    rw [zcomp_cube_eq_ball]
    norm_num
  obtain ⟨μ, hμ⟩ := (Hμ γ hγ hsmall.2.1 M hM hrot).1 0
  have hbound := HF γ hγ hsmall.1 M hM hrot 0 (1 / 9) (by norm_num) le_rfl hQball.ge
  obtain ⟨η, hη, hη1, hF⟩ := energy_gap_on_ninth M hγ hsmall.2.2.2.2 μ hμ
    (HP γ hγ hsmall.2.2.1 M hM hrot μ hμ).2.2.1
    (by simpa only [← hQball, Q, L] using hbound)
  let Y : (ℤ → ShellField d) → Mat d := fun ω ↦ (volume Q).toReal⁻¹ • μ ω Q
  have hYmeas : Measurable Y := by
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    have h := hμ.2.1 Q (measurableSet_cube (0 : Vec d) (-2))
    exact (measurable_pi_iff.1 (measurable_pi_iff.1 h i) j).const_mul _
  refine ⟨η, hη, hη1, fun m hm ↦ ?_⟩
  let F := Y ⁻¹' allUnitEnergyGE (2 * η)
  let E (j : ℕ) := (fun ω ↦ energyTensor M (m j) (cube 0 (m j - 2)) ω) ⁻¹' allUnitEnergyGE η
  have hFm : MeasurableSet F := hYmeas (measurableSet_allUnitEnergyGE _)
  have hEm (j : ℕ) : MeasurableSet (E j) := by
    refine (measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_)
      (measurableSet_allUnitEnergyGE η)
    exact gncells_measurable_energyTensor M (m j) (m j - 2) 0 (cube_sub_two_subset (0 : Vec d) (m j)) a b
  have hP := ivbridge_shellLaw M hM hcstar.1
  have hpres := Shell.measurePreserving_dilate hP
  apply qmix_ae_frequently_shift M.P.toMeasure M.shellPrefix.independent
    (fun l ↦ ShellField.triadicScale γ (-l))
    (fun l ↦ ShellField.measurable_triadicScale γ (-l)) hpres m hm hFm hF hEm
  have hlim := (HY γ hγ hsmall.2.2.2.1 M hM hrot 0 μ hμ (-2) 0
    (by simpa only [AnomalousScaling.TwoLevel.latticePt_zero] using hQ) 1 zero_lt_one).comp
      (tendsto_viscosity_atTop hγ M.nu_pos hm)
  simp only [Function.comp_def, Real.rpow_one] at hlim
  have hzero := ENNReal.Tendsto.div_const hlim (Or.inr (ENNReal.ofReal_pos.2 hη).ne')
  rw [ENNReal.zero_div] at hzero
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ bot_le) (fun j ↦ energy_loss_le M hM hcstar.1 hγ μ hμ hη (m j))
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

end QuenchedIntermittency
