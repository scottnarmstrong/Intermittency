module

public import SpontaneousStochasticity.Reinsert.CommutatorMatrix
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-! # The diffusivity factor in the reinsertion commutator -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Radial Algsuperdiff.Section4.Support Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal Convolution Matrix.Norms.Elementwise

private theorem reinsertion_continuous_norm_sup {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) :
    let M := eLpNorm f ∞ (volume.restrict U)
    M < ∞ ∧ ∀ x ∈ U, f x ≤ M.toReal := by
  intro M
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  have hm : MemLp f ∞ (volume.restrict U) := by
    refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
    exact (ae_restrict_mem hU.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx)
  have he : ∀ᵐ x ∂volume.restrict U, max (f x - M.toReal) 0 = 0 := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, Real.enorm_eq_ofReal (hn x)] at hx
    have h := ENNReal.toReal_mono hm.eLpNorm_ne_top hx
    rw [ENNReal.toReal_ofReal (hn x)] at h
    exact max_eq_right (sub_nonpos.mpr h)
  refine ⟨hm.eLpNorm_lt_top, fun x hx => ?_⟩
  have hc : ContinuousOn (fun x => max (f x - M.toReal) 0) U :=
    ((hf.sub continuous_const).max continuous_const).continuousOn
  have hx' := Measure.eqOn_open_of_ae_eq he hU.isOpen hc continuousOn_const hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx')

private theorem reinsertion_entry_derivative_le {d : ℕ} {H : CoeffField d}
    {x : Vec d} (h : DifferentiableAt ℝ H x) (i j : Fin d) :
    ‖fderiv ℝ (fun y => H y i j) x‖ ≤ ‖fderiv ℝ H x‖ := by
  let L : Mat d →L[ℝ] ℝ := Algsuperdiff.Section3.Provider.Stream.matrixEntryCLM i j
  have hL : ∀ M : Mat d, ‖L M‖ ≤ ‖M‖ := fun M =>
    (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
  have he : HasFDerivAt (fun y => H y i j) (L.comp (fderiv ℝ H x)) x :=
    L.hasFDerivAt.comp x h.hasFDerivAt
  rw [he.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  exact (hL _).trans ((fderiv ℝ H x).le_opNorm v)

/-- The normalized commutator at sections/05-contraction.tex:330. The two shell gauges include
inverse diffusivity, so the estimate is for the normalized commutator. The spatial oscillation is
scaled by the inverse side length. -/
theorem exists_reinsertion_normalized_radial_commutator {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (z : Vec d) (σ : ℝ), 0 < σ →
    let r := (3 : ℝ) ^ m
    let Q := openCube z r
    ∀ (u : H1Function Q) (H : CoeffField d), ContDiff ℝ 2 H →
    let F (x : Vec d) := matVecMul (H x - H z) (u.grad x)
    let R := (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Q.indicator (fun x => HilbertVec.ofVec (F x))) z
    (ENNReal.ofReal σ)⁻¹ * ‖R‖ₑ ≤
      ENNReal.ofReal C * forcingHolderGauge m σ Q H *
        ENNReal.ofReal (r⁻¹ * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun)) := by
  obtain ⟨C, hC, HC⟩ := exists_reinsertion_radial_commutator_bound ζ hζ hζc hζs
  refine ⟨C * (d : ℝ), mul_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro m z σ hσ r Q u H hH F R
  let M := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞ (volume.restrict Q)
  let O := normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hdom := Resolvent.killed_openCube_domain z r
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by norm_num)
  obtain ⟨hM', hm⟩ := reinsertion_continuous_norm_sup hdom
    (ShellField.matrixDerivativeNorm_continuous.comp hD) (fun _ => ShellField.matrixDerivativeNorm_nonneg _)
  have hM : M < ∞ := hM'
  have hentry (i j : Fin d) : ContDiff ℝ 1 (fun x => H x i j) :=
    contDiff_pi.mp (contDiff_pi.mp (hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i) j
  have hbound (i j : Fin d) (x : Vec d) (hx : x ∈ Q) :
      ‖fderiv ℝ (fun y => H y i j) x‖ ≤ (d : ℝ) * M.toReal :=
    (reinsertion_entry_derivative_le (hH.differentiable (by norm_num) x) i j).trans
      ((norm_le_dim_mul_matrixDerivativeNorm _).trans
        (mul_le_mul_of_nonneg_left (hm x hx) (Nat.cast_nonneg _)))
  have hb : ‖R‖ ≤ C * ((d : ℝ) * M.toReal) * O :=
    HC m z u H hentry _ (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hbound
  have hO : 0 ≤ O := normalizedL2On_nonneg _ _
  have hnorm : ‖R‖ₑ ≤ ENNReal.ofReal (C * (d : ℝ)) * M * ENNReal.ofReal O := by
    rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by ring))
  have hg : ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal r * M) ≤ forcingHolderGauge m σ Q H := by
    unfold forcingHolderGauge
    exact mul_le_mul_right le_self_add _
  calc
    _ ≤ (ENNReal.ofReal σ)⁻¹ * (ENNReal.ofReal (C * (d : ℝ)) * M * ENNReal.ofReal O) := by gcongr
    _ = ENNReal.ofReal (C * (d : ℝ)) * (ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal r * M)) *
        ENNReal.ofReal (r⁻¹ * O) := by
      rw [ENNReal.ofReal_inv_of_pos hσ, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
        ENNReal.ofReal_inv_of_pos hr]
      have hcancel := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      calc
        _ = _ * (ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹) := by rw [hcancel, mul_one]
        _ = _ := by ac_rfl
    _ ≤ _ := by gcongr

end SpontaneousStochasticity.Reinsert
