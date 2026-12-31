module

public import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.KBridge.Occupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The closed-cube exit transform

The killed occupation of the constant load integrates the discount up to
the first exit. Uniform convergence of the continuous representatives then
gives uniform convergence of the transforms on the closure.
-/

public section

namespace SpontaneousStochasticity.Closed

open Homogenization MarkovProcess MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev Interfaces.Closed
open scoped ENNReal Topology BoundedContinuousFunction

private theorem closed_discount_integral (lam T : ℝ) (hT : 0 ≤ T) :
    lam * (∫ t in Ico (0 : ℝ) T, Real.exp (-lam * t)) = 1 - Real.exp (-lam * T) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) t := by
    simpa only [mul_comm (Real.exp _), mul_one, id_eq] using
      ((hasDerivAt_id t).const_mul (-lam)).exp
  have hc : Continuous (fun t : ℝ => -lam * Real.exp (-lam * t)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hT, integral_const_mul, mul_zero, Real.exp_zero] at hi
  rw [integral_Ico_eq_integral_Ioc]
  linarith only [hi, neg_mul lam (∫ t in Ioc (0 : ℝ) T, Real.exp (-lam * t))]

private theorem closed_exit_laplace {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q)
    {lam : ℝ} (hlam : 0 ≤ lam) (P : PathLaw d)
    (hmean : (∫⁻ w, ContinuousPath.exitTime Q w ∂P.toMeasure) < ⊤) :
    1 - lam * (∫ w, Viscous.cubeOccupation Q lam (1 : Q →ᵇ ℝ) w ∂P.toMeasure) =
      ∫ w, (if ContinuousPath.exitTime Q w = ⊤ then 0 else
        Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal)) ∂P.toMeasure := by
  let τ (w : ContinuousPath (Vec d)) := ContinuousPath.exitTime Q w
  let F (w : ContinuousPath (Vec d)) := Viscous.occupationIntegral Q lam (fun _ => 1) w
  have hF : Integrable F P.toMeasure :=
    Viscous.integrable_occupationIntegral hQ hlam measurable_const
      (D := 1) (fun _ => abs_one.le) hmean
  have hocc (w) : Viscous.cubeOccupation Q lam (1 : Q →ᵇ ℝ) w = F w := by
    apply setIntegral_congr_fun
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    intro t ht
    have hw : w (Real.toNNReal t) ∈ Q :=
      ContinuousPath.mem_of_lt_exitTime Q w _ ht.2
    change Real.exp (-lam * t) * Viscous.extendCubeDatum Q 1 (w (Real.toNNReal t)) = _
    rw [Viscous.extendCubeDatum_apply, dite_eq_left hw]
    rfl
  have hfin : ∀ᵐ w ∂P.toMeasure, τ w < ⊤ :=
    ae_lt_top' (ContinuousPath.measurable_exitTime Q hQ).aemeasurable hmean.ne
  have he : (fun w => 1 - lam * F w) =ᵐ[P.toMeasure] fun w =>
      if τ w = ⊤ then 0 else Real.exp (-lam * (τ w).toReal) := by
    filter_upwards [hfin] with w hw
    rw [ite_eq_right hw.ne]
    have hset : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ w} = Ico 0 (τ w).toReal := by
      ext t
      exact and_congr_right fun ht => ENNReal.ofReal_lt_iff_lt_toReal ht hw.ne
    have hi : F w = ∫ t in Ico (0 : ℝ) (τ w).toReal, Real.exp (-lam * t) := by
      simp only [F, Viscous.occupationIntegral, mul_one]
      change (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ w},
        Real.exp (-lam * t)) = _
      rw [hset]
    rw [hi, closed_discount_integral _ _ ENNReal.toReal_nonneg, sub_sub_cancel]
  simp_rw [hocc]
  rw [← integral_congr_ae he, integral_sub (integrable_const _) (hF.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The extension of the interior exit transform has a uniform closed-cube limit. -/
theorem closedCubeExitTransformStmt_cond : closedCubeExitTransformStmt := by
  intro d hd gamma cstar hg P _ E _ j _ M n lam adjoint j' z r hr Q f u hu ext
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  constructor
  · intro nu L hL x
    let g : Q →ᵇ ℝ := 1
    have hfg : (f.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] Viscous.extendCubeDatum Q g := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict Q) (1 : ℝ),
        ae_restrict_mem (killed_openCube_domain z r).isOpen.measurableSet] with y hy hyQ
      exact hy.trans (by
        rw [Viscous.extendCubeDatum_apply, dite_eq_left hyQ]
        rfl)
    have hocc := KBridge.killedResolventRep_eq_occupation hd hg j' nu hL z hr
      lam.property.le g f.1 hfg f.2 x.2
    change 1 - (lam : ℝ) * killedResolventRep hd hg j' z hr nu.property lam.property.le
      f.1 f.2 ⟨x.1, subset_closure x.2⟩ = _
    rw [hocc]
    exact closed_exit_laplace (killed_openCube_domain z r).isOpen lam.property.le _
      ((hL.2 z r hr).1 x.1 x.2)
  · let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
      (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
    exact tendsto_const_nhds.sub (tendsto_const_nhds.smul hu.1)

end SpontaneousStochasticity.Closed
