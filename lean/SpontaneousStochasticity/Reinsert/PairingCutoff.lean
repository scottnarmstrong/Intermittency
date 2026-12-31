module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Homogenization.Ambient.Euclidean
public import Homogenization.CoarseGraining.Definitions
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Radial.Mollifier

/-! # The common test for the pairing and diffusivity -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory

/-- Dilating half of the unit-mass radial bump gives the common test in
sections/05-contraction.tex:352–360, with exact normalized mass one half. -/
theorem reinsertion_pairing_cutoff {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hnn : ∀ x, 0 ≤ ζ x) (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)})
    (hmass : ∫ x, ζ x = 1) (m : ℤ) :
    let r := (3 : ℝ) ^ m
    let Q := openCube (0 : Vec d) r
    let χ := fun x => (1 / 2 : ℝ) * ζ (r⁻¹ • x)
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧
      tsupport χ ⊆ Q ∧ volumeAverage Q χ = 1 / 2 := by
  intro r Q χ
  have hr : 0 < r := by dsimp only [r]; positivity
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => r⁻¹ • x) := contDiff_id.const_smul _
  have hsupp : tsupport χ ⊆ Q := by
    have hpre : tsupport χ ⊆ (fun x : Vec d => r⁻¹ • x) ⁻¹' tsupport ζ := by
      apply closure_minimal _ (isClosed_closure.preimage hc.continuous)
      intro x hx
      apply subset_tsupport ζ
      intro hz
      exact hx (show χ x = 0 by dsimp only [χ]; rw [hz, mul_zero])
    intro x hx
    have hx' : euclideanNorm (r⁻¹ • x) < 1 / 2 := hs (hpre hx)
    rw [euclideanNorm_eq_norm_ofVec] at hx'
    have hnorm := (HilbertVec.norm_le_norm_ofVec (r⁻¹ • x)).trans_lt hx'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] at hnorm
    rw [show Q = Metric.ball (0 : Vec d) (r / 2) from Classical.openCube_eq_supBall 0 hr,
      Metric.mem_ball, dist_zero_right]
    exact ((div_lt_iff₀ hr).mp hnorm).trans_eq (by ring)
  refine ⟨contDiff_const.mul (hζ.comp hc), (hcs.comp_smul (inv_ne_zero hr.ne')).mul_left,
    fun x => mul_nonneg (by norm_num) (hnn _), hsupp, ?_⟩
  have hzero (x : Vec d) (hx : x ∉ Q) : χ x = 0 := by
    by_contra hn
    exact hx (hsupp (subset_tsupport χ hn))
  rw [volumeAverage, setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    show volume Q = ENNReal.ofReal (r ^ d) from Classical.volume_openCube_side _ hr,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  change (r ^ d)⁻¹ * (∫ x, (1 / 2 : ℝ) * ζ (r⁻¹ • x)) = 1 / 2
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume ζ _ (hR := inv_nonneg.mpr hr.le),
    Module.finrank_pi, Fintype.card_fin, hmass, smul_eq_mul, mul_one, inv_pow, inv_inv]
  field_simp

end SpontaneousStochasticity.Reinsert
