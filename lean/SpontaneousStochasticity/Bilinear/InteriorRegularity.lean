module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Bilinear.InteriorScales
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison

/-! # The common signed interior regularity estimate on a parent cell -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Pairing Set
open DivergenceFormProcess.Form
open CutoffRegularity Holdercut Perturb
open scoped ENNReal

/-- Take the regularity estimate on the parent cell, keep its depth and
both signs on a single event, and use the continuous representative on
the closure of the inner cell. The complementary spatial weights give
inverse cell side length as in sections/06-rate.tex:385–388. -/
theorem bilinear_parent_regularity (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (hsmall : γ ≤ gamma0) (n : ℤ) (z : Vec d) (ν : {v : ℝ // 0 < v}),
        let β := Creg * Real.sqrt γ
        let hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 :=
          ⟨(CoarseObservables.cutoffABKModel P hP ν).shellPrefix.gamma_pos, hsmall.trans hcap⟩
        let X := literalCutoffDepth hP ν C1 (1 - β) kC (n + 2) z
        let W := openCube z ((3 : ℝ) ^ (n + 2))
        let U := openCube z ((3 : ℝ) ^ (n + 1))
        let σ := (effectiveDiffusivity P hP (n + 2) ν : ℝ)
        Measurable X ∧
        (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
          ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) ∧
        ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
          ∀ (adjoint : Bool) (g : Vec d → Vec d) (u : H1Function W),
            holdercutDataSeminorm W g < ∞ →
            IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) +
              (if adjoint then (-1 : ℝ) else 1) • anchoredStream hγ ⟨j, hj⟩ x) W u g →
            ∃ v : H1Function U, v.grad = u.grad ∧
              v.toFun =ᵐ[volume.restrict U] u.toFun ∧ ContinuousOn v.toFun (closure U) ∧
              ENNReal.ofReal ((3 : ℝ) ^ (-β * (n : ℝ))) *
                pairingHolderSeminormOn U (1 - β) v.toFun ≤ ENNReal.ofReal
                  (Creg * (3 : ℝ) ^ (β * (X j : ℝ)) * ((3 : ℝ) ^ n)⁻¹ *
                    holdercutEstimateDatum (n + 2) z σ u.toFun g) := by
  obtain ⟨kC, C1, gamma0, _, _, hCreg, hg0, hcap, hβcap, htests⟩ := hreg
  refine ⟨kC, C1, gamma0, hg0, hcap, hβcap, ?_⟩
  intro γ P hP hsmall n z ν β hγ X W U σ
  have hC : 0 < Creg := zero_lt_one.trans_le hCreg
  have hβ : 0 ≤ β := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hβ' : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hC.le).trans hβcap
  have hα : 0 < 1 - β := by linarith only [hβ']
  obtain ⟨_, _, hXm, _, htail, hae⟩ := htests hP hsmall (n + 2) z ν (1 - β) hα le_rfl
  refine ⟨hXm, fun l => ?_, ?_⟩
  · have he : -((1 - (1 - β)) ^ 2 * ((l : ℝ) - Creg)) / (Creg * γ) =
        -Creg * ((l : ℝ) - Creg) := by
      rw [sub_sub_cancel]
      dsimp only [β]
      rw [mul_pow, Real.sq_sqrt hγ.1.le]
      field_simp [hγ.1.ne']
    rw [← he]
    exact htail l
  · filter_upwards [hae] with j hj
    obtain ⟨_, hjreg, htest⟩ := hj
    refine ⟨hjreg, ?_⟩
    intro adjoint g u hg hu
    have hsub : U ⊆ W := by
      change openCube z ((3 : ℝ) ^ (n + 1)) ⊆ openCube z ((3 : ℝ) ^ (n + 2))
      rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.ball_subset_ball
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
    have hU : IsOpen U := by
      change IsOpen (openCube z ((3 : ℝ) ^ (n + 1)))
      rw [Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.isOpen_ball
    have hw : IsDivFormWeakSolutionOn
        (fun x => (ν : ℝ) • (1 : Mat d) +
          (if !adjoint then (1 : ℝ) else -1) • anchoredStream hγ ⟨j, hjreg⟩ x) W u g := by
      cases adjoint <;> exact hu
    have hU' : U = openCube z ((3 : ℝ) ^ (n + 2 - 1)) := by
      change openCube z ((3 : ℝ) ^ (n + 1)) = openCube z ((3 : ℝ) ^ (n + 2 - 1))
      rw [show n + 2 - 1 = n + 1 by omega]
    obtain ⟨v, hva, -, -, hv⟩ := (htest (!adjoint) none (by simp) g hg u hw U (Or.inl hU')).1
    rw [inter_eq_left.mpr hsub] at hva
    let M := holdercutEstimateDatum (n + 2) z σ u.toFun g
    let B := Creg * (3 : ℝ) ^ (β * (X j : ℝ))
    let K := B * M * ((3 : ℝ) ^ ((1 - β) * (n : ℝ)))⁻¹
    have hM : 0 ≤ M := by
      change 0 ≤ holdercutEstimateDatum (n + 2) z σ u.toFun g
      unfold holdercutEstimateDatum Classical.normalizedCubeOscillation
      exact add_nonneg (normalizedL2On_nonneg _ _)
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (effectiveDiffusivity P hP (n + 2) ν).2.le)
          (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    have hK : 0 ≤ K := by dsimp only [K, B]; positivity
    have hbound (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) :
        |v x - v y| ≤ K * euclideanDist x y ^ (1 - β) := by
      have hscale : (3 : ℝ) ^ ((1 - β) * (n : ℝ)) ≤
          (3 : ℝ) ^ ((1 - β) * ((n + 2 : ℤ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hα.le
        exact_mod_cast (show n ≤ n + 2 by omega)
      have hdepth : (3 : ℝ) ^ ((1 - (1 - β)) * (X j : ℝ) / 2) ≤ (3 : ℝ) ^ (β * (X j : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [sub_sub_cancel]
        exact div_le_self (mul_nonneg hβ (Nat.cast_nonneg _)) (by norm_num)
      have h := (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans (hv x hx y hy)
      have h' := h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdepth hC.le) hM)
        (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))
      calc
        _ ≤ ((3 : ℝ) ^ ((1 - β) * (n : ℝ)))⁻¹ *
            (B * M * euclideanDist x y ^ (1 - β)) :=
          (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)).2 h'
        _ = _ := by dsimp only [K]; ring
    obtain ⟨w, hwEq, hwc, hwH⟩ := Holderlocal.exists_closed_holderlocal_representative hα hK hbound
    have hwa : w =ᵐ[volume.restrict U] u.toFun := by
      filter_upwards [ae_restrict_mem hU.measurableSet, hva] with x hx hxe
      exact (hwEq hx).trans hxe
    let uU := u.restrict hU hsub
    let wU := h1FunctionWithAeRepresentative uU w hwa
    refine ⟨wU, rfl, hwa, hwc, ?_⟩
    have hs : pairingHolderSeminormOn U (1 - β) w ≤ ENNReal.ofReal K :=
      perturb_holder_le_of_pairs fun x hx y hy =>
        Real.norm_eq_abs _ ▸ hwH x (subset_closure hx) y (subset_closure hy)
    refine (mul_le_mul_right hs _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [K]
    linear_combination B * M * bilinear_holder_weights_mul β n

end SpontaneousStochasticity.Bilinear
