module

public import SpontaneousStochasticity.Reinsert.CutoffOscillation
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Reinsert.Close.HolderCoverMoment
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Energy.AverageMoment
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The oscillation moment on the cube inside the radial test window -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory FractionalNecas Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The order-p oscillation bound follows from the radial pointwise
estimate once the averaged gradient and budget have their moments.
The normalization is at the base scale, independently of the size of
the cube on which the average is taken. -/
theorem reinsertion_radial_oscillation_moment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : ℝ≥0∞) (hp : 1 ≤ p) (m : ℤ) (z : Vec d) :
    let r := (3 : ℝ) ^ (m + 2)
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let U := openCube z r
    let η := necasCubeMeasure z r
    ∀ (w : Ω → H1Function Q),
      (@AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) →
    ∀ (A B : Ω → ℝ≥0∞) (c : ℝ≥0∞), c < ∞ → MemLp A p μ → MemLp B p μ →
      (∀ᵐ ω ∂μ, (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
        eLpNorm (fun x => (w ω).toFun x - volumeAverage U (w ω).toFun) 2 η ≤ c * (A ω + B ω)) →
    let O (ω : Ω) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
    MemLp O p μ ∧ eLpNorm O p μ ≤ c * (eLpNorm A p μ + eLpNorm B p μ) := by
  intro r Q U η w hw A B c hc hA hB hpt O
  have hr : 0 < r := by dsimp only [r]; positivity
  have hdom := Resolvent.killed_openCube_domain z r
  have hsub : U ⊆ Q := by
    change openCube z r ⊆ openCube z ((3 : ℝ) ^ (m + 3))
    rw [Classical.openCube_eq_supBall z hr, Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let : IsFiniteMeasure (volumeMeasureOn U) := hdom.isFiniteMeasure_restrict_volume
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  let v (ω : Ω) := (w ω).restrict hdom.isOpen hsub
  have hv : AEMeasurable (fun ω => (v ω).toScalarL2) μ :=
    reinsertion_holder_restrict_measurable hsub hdom.isOpen hw
  have hOm : AEMeasurable O μ := by
    change AEMeasurable (fun ω => (3 : ℝ) ^ (-m) *
      Classical.normalizedCubeOscillation U (v ω).toFun) μ
    simp_rw [SpontaneousStochasticity.Blocksetup.blocksetup_oscillation_eq_norm]
    have hn := subAverageValueCLM.continuous.norm.measurable.comp_aemeasurable hv
    exact (hn.const_mul _).const_mul _
  have hOae : ∀ᵐ ω ∂μ, ‖O ω‖ₑ ≤ c * ‖(A + B) ω‖ₑ := by
    filter_upwards [hpt] with ω hb
    let u := v ω
    let f (x : Vec d) := u.toFun x - volumeAverage U u.toFun
    have hf : MemLp f 2 η := by
      have h := u.subAverage.memL2
      have he : u.subAverage.toFun = f := by
        funext x
        change u.toFun x + (-volumeAverage U u.toFun) = _
        exact (sub_eq_add_neg _ _).symm
      rw [he] at h
      rw [show η = necasCubeMeasure z r from rfl, necas_cube_measure_eq_restrict z hr]
      exact h.smul_measure ENNReal.ofReal_ne_top
    have hO0 : 0 ≤ O ω :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    have hnorm : (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ * eLpNorm f 2 η =
        ENNReal.ofReal (O ω) := by
      rw [← Energy.block_normalizedL2On_eq_eLpNorm z hr hf,
        ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (3 : ℝ) ^ m),
        ← ENNReal.ofReal_mul (by positivity), ← zpow_neg]
      congr 2
      simp only [Classical.normalizedCubeOscillation, normalizedL2On, f, u, v,
        Real.norm_eq_abs, sq_abs]
      rfl
    rw [Real.enorm_eq_ofReal hO0, ← hnorm, enorm_eq_self, Pi.add_apply]
    exact hb
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hOm.aestronglyMeasurable hOae
  exact ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top hc (hA.add hB).eLpNorm_lt_top)),
    hn.trans (mul_le_mul_right (eLpNorm_add_le hp) _)⟩

end SpontaneousStochasticity.Reinsert
