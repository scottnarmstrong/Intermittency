module

public import SpontaneousStochasticity.Reinsert.Commutator
public import SpontaneousStochasticity.Radial.FluxConvolution
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The matrix commutator for the mollified reinsertion equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Radial Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

/-- The spatial commutator in sections/05-contraction.tex:327–330, as a
vector convolution on the cube containing the kernel. A coordinate derivative
bound on the normalized coefficient is sufficient in either orientation. -/
theorem exists_reinsertion_radial_commutator_bound {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (z : Vec d),
    let Q := openCube z ((3 : ℝ) ^ m)
    ∀ (u : H1Function Q) (H : CoeffField d),
    (∀ i j, ContDiff ℝ 1 (fun x => H x i j)) →
    ∀ L : ℝ, 0 ≤ L → (∀ i j, ∀ x ∈ Q, ‖fderiv ℝ (fun y => H y i j) x‖ ≤ L) →
    let F (x : Vec d) := matVecMul (H x - H z) (u.grad x)
    ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Q.indicator (fun x => HilbertVec.ofVec (F x))) z‖ ≤
      C * L * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun) := by
  obtain ⟨C, hC, hentry⟩ := exists_reinsertion_radial_commutator_entry_bound ζ hζ hζc hζs
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro m z Q u H hH L hL hder F
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hQball : Q = Metric.ball z (r / 2) := Classical.openCube_eq_supBall z hr
  have hQ : MeasurableSet Q := hQball ▸ Metric.isOpen_ball.measurableSet
  have hQc : IsCompact (closure Q) := by
    rw [hQball]
    exact Metric.isBounded_ball.isCompact_closure
  let κ (x : Vec d) := radialMollifier ζ m (z - x)
  let A (i j : Fin d) (x : Vec d) := H x i j - H z i j
  have hA (i j : Fin d) : MemLp (A i j) ∞ (volume.restrict Q) := by
    have hc : Continuous (A i j) := (hH i j).continuous.sub continuous_const
    obtain ⟨K, hK⟩ := hQc.exists_bound_of_continuousOn hc.continuousOn
    apply memLp_top_of_bound hc.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem hQ] with x hx using hK x (subset_closure hx)
  have hcoeff (i j : Fin d) : MemLp (fun x => A i j x * u.grad x j) 2 (volume.restrict Q) :=
    (hA i j).fun_mul (r := 2) (u.grad_memL2 j)
  have hF : MemVectorL2 Q F := by
    rw [MemVectorL2, memLp_pi_iff]
    intro i
    exact memLp_finsetSum Finset.univ (fun j _ => hcoeff i j)
  have hκ₂ : MemLp κ 2 (volume.restrict Q) := by
    have hc : Continuous (radialMollifier ζ m) := by
      exact continuous_const.mul (hζ.continuous.comp (continuous_id.const_smul r⁻¹))
    have hcs : HasCompactSupport (radialMollifier ζ m) :=
      (hζc.comp_smul (inv_ne_zero hr.ne')).mul_left
    exact ((hc.memLp_of_hasCompactSupport hcs).comp_measurePreserving
      (volume.measurePreserving_sub_left z)).restrict Q
  have hint (i j : Fin d) :
      Integrable (fun x => κ x * (A i j x * u.grad x j)) (volume.restrict Q) :=
    memLp_one_iff_integrable.mp (hκ₂.fun_mul (r := 1) (hcoeff i j))
  let a (i : Fin d) := ∫ x in Q, κ x * F x i
  rw [radial_flux_convolution_eq z m hQ ζ hζ.continuous hζc hF]
  change ‖HilbertVec.ofVec a‖ ≤ _
  let M := C * L * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC hL) (normalizedL2On_nonneg _ _)
  have ha (i : Fin d) : |a i| ≤ (d : ℝ) * M := by
    have he : a i = ∑ j : Fin d, ∫ x in Q, u.grad x j * (κ x * A i j x) := by
      calc
        a i = ∫ x in Q, ∑ j : Fin d, κ x * (A i j x * u.grad x j) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => Finset.mul_sum ..
        _ = ∑ j : Fin d, ∫ x in Q, κ x * (A i j x * u.grad x j) :=
          integral_finsetSum _ (fun j _ => hint i j)
        _ = _ := Finset.sum_congr rfl fun j _ =>
          integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [he]
    calc
      _ ≤ ∑ j : Fin d, |∫ x in Q, u.grad x j * (κ x * A i j x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, M := Finset.sum_le_sum fun j _ =>
        hentry m z j u (fun x => H x i j) (hH i j) L hL (hder i j)
      _ = (d : ℝ) * M := by simp
  have han : ‖a‖ ≤ (d : ℝ) * M :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hM)).2
      (fun i => by simpa only [Real.norm_eq_abs] using ha i)
  calc
    ‖HilbertVec.ofVec a‖ ≤ (d : ℝ) * ‖a‖ := HilbertVec.norm_ofVec_le_mul_norm _
    _ ≤ (d : ℝ) * ((d : ℝ) * M) := mul_le_mul_of_nonneg_left han (Nat.cast_nonneg d)
    _ = _ := by dsimp [M]; ring

end SpontaneousStochasticity.Reinsert
