module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.UniformEnergy
import SpontaneousStochasticity.Dirmean.GoodDepth
import SpontaneousStochasticity.Dirmean.GlobalEnergy
import SpontaneousStochasticity.Dirmean.SignedCutoff
import SpontaneousStochasticity.Dirmean.MeasurablePotential
import SpontaneousStochasticity.Dirmean.LpRestriction
import SpontaneousStochasticity.Dirmean.HolderRepresentative
import SpontaneousStochasticity.Dirmean.HolderMoment
import SpontaneousStochasticity.Dirmean.LocalHolder
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The uniform order-16/3 Dirichlet Hölder bound -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel coefficientCutoff_apply)
open Interfaces.Dirmean
open scoped ENNReal

private theorem dirichlet_holder_inner_subset {d : ℕ} (z : Vec d) {i j : ℤ} (h : i ≤ j) :
    openCube z ((3 : ℝ) ^ i) ⊆ openCube z ((3 : ℝ) ^ j) := by
  rw [Classical.openCube_eq_supBall z (zpow_pos (by norm_num) _),
    Classical.openCube_eq_supBall z (zpow_pos (by norm_num) _)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

/-- The order-16/3 moment is uniform over the cells and both orientations.
It uses the common fixed-cutoff energy and regularity constants. -/
theorem dirichletHolderUniformStmt_holds : dirichletHolderUniformStmt := by
  intro d cstar hd hcstar Creg hreg
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨B, γE, hB, hγE, hγE', Henergy⟩ := dirichlet_local_energy_majorant d cstar hcstar
  obtain ⟨γH, C, hγH, _, hβH, hC, HH⟩ :=
    exists_dirichlet_local_holder_prefactor d cstar hcstar Creg hreg
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact h
  have hCreg₀ := zero_le_one.trans hCreg
  let γ₀ := min γE γH
  let C₄ := C ^ (1 / 16 : ℝ) * B
  have hβ₀ : Creg * Real.sqrt γ₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hCreg₀).trans hβH
  refine ⟨C₄, γ₀, mul_pos (Real.rpow_pos_of_pos hC _) hB,
    lt_min hγE hγH, (min_le_left _ _).trans hγE', hβ₀, ?_⟩
  intro γ hγ hsmall P hP ν m k hk n Q s β κ A i adjoint w hw l z hz V
  have hk₃ := dirichlet_scale_ge_three hd hk
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  have hV := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hVU : V ⊆ U := dirichlet_holder_inner_subset z (by omega)
  have hUQ : U ⊆ Q :=
    (dirichlet_holder_inner_subset z (by omega : m + 2 ≤ m + k + 1)).trans
      (dirichlet_patch_top_subset hk₃ hz)
  have hVQ := hVU.trans hUQ
  let e := basisVec i
  have he : ‖HilbertVec.ofVec e‖ = 1 := by
    have he' : ‖HilbertVec.ofVec e‖ ^ 2 = 1 := by rw [HilbertVec.norm_sq_eq_vecDot]; exact vecNormSq_basisVec i
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he'.trans (one_pow _).symm)
  let κs := fun ω x => (if adjoint then (-1 : ℝ) else 1) • κ ω x
  let As := fun ω x => Interfaces.Compare.comparisonOrient adjoint (A ω x)
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel (d := d) (Set.Iic m)⟩
  obtain ⟨hfield, hAs, hAm, hκ, hσ⟩ := dirichlet_signed_cutoff hP ν m adjoint
  have hEll (ω : ShellSequence d) : ∃ L, IsEllipticFieldOn ν L Q (As ω) := by
    have heq : As ω = fun x => (ν : ℝ) • (1 : Mat d) + κs ω x := funext (hAs ω)
    rw [heq]
    exact Resolvent.killed_exists_viscous_ellipticity (Resolvent.killed_openCube_domain 0 _)
      ν.2 (hκ.2.2.1 ω) (hκ.2.1 ω).continuousOn
  obtain ⟨p, _, hp, _, hclass⟩ := exists_dirichlet_measurable_classes n ν e he As hAm hEll
  obtain ⟨restrict, hrestrict, hrestr⟩ := exists_dirichlet_Lp_restriction
    (E := ℝ) (Measure.restrict_mono hVQ (le_refl (volume : Measure (Vec d))))
  let pV := restrict ∘ p
  have hpV : Measurable pV := hrestrict.measurable.comp hp
  have hpw : ∀ᵐ ω ∂P.toMeasure, (pV ω : Vec d → ℝ) =ᵐ[volumeMeasureOn V] (w ω).toFun := by
    filter_upwards [hw] with ω hω
    exact (hrestr (p ω)).trans (ae_mono (Measure.restrict_mono hVQ le_rfl)
      ((hclass ω (w ω) hω).1 ▸ (w ω).coeFn_toScalarL2))
  obtain ⟨Y, hYm, hYn, hYe⟩ := Henergy γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m m k hk₃
    κs G hfield hκ e z he hz
  have hY : ∀ᵐ ω ∂P.toMeasure, Interfaces.Energy.blockNormalizedEnergy ν s U (w ω).grad ≤ Y ω := by
    filter_upwards [hYe, hw] with ω hY hω
    have has : As ω = fun x => (ν : ℝ) • (1 : Mat d) + κs ω x := funext (hAs ω)
    have h := hY (w ω) (has ▸ hω)
    simpa only [hσ] using h
  obtain ⟨R, hRm, hRn, hlocal⟩ := HH γ hγ (hsmall.trans (min_le_right _ _)) P hP ν m z
  have hrep : ∀ᵐ ω ∂P.toMeasure, ∃ v : Vec d → ℝ,
      v =ᵐ[volumeMeasureOn V] (w ω).toFun ∧
        Pairing.holderPairNorm m β s V v 0 ≤ R ω * ENNReal.ofReal (Y ω) ∧
          R ω * ENNReal.ofReal (Y ω) < ⊤ := by
    filter_upwards [hlocal, hw, hY] with ω ⟨hRω, hloc⟩ hω hYω
    let f := (w ω).restrict hU.isOpen hUQ
    have hf := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hU.isOpen hUQ hω.2
    obtain ⟨v, hve, hbound⟩ := hloc adjoint f hf
    exact ⟨v, hve, hbound.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hYω) _),
      ENNReal.mul_lt_top hRω ENNReal.ofReal_lt_top⟩
  have hβ : β < 1 := ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hCreg₀).trans hβ₀).trans_lt
    (by norm_num)
  obtain ⟨v, hv, hve, hvM, hvB⟩ :=
    exists_dirichlet_holder_representative hV m hβ hpV.aemeasurable hpw hrep
  refine ⟨v, ?_, hvM, ?_⟩
  · filter_upwards [hv] with ω hω
    have hω' := (ae_restrict_iff' hV.isOpen.measurableSet).mp hω
    apply (ae_restrict_iff' (Resolvent.killed_openCube_domain 0 _).isOpen.measurableSet).mpr
    filter_upwards [hω'] with x hx _
    by_cases h : x ∈ V
    · exact hx h
    · exact hve ω x h
  · exact dirichlet_holder_moment_of_product hC.le hRm.aemeasurable hYm hRn hYn hvB

end SpontaneousStochasticity.Dirmean
