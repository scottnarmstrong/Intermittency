module

public import SpontaneousStochasticity.Omit.HessianPoincare
import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common Jacobian bound for the vector oscillation -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support

/-- Componentwise weak Jacobian estimates imply the Euclidean vector
oscillation estimate with a dimension-only constant. -/
theorem exists_omission_vector_poincare (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      let U := openCube z r
      ∀ (f : Fin d → H1Function U) (J : Vec d → ℝ), MemLp J 2 (volume.restrict U) →
      (∀ i j, ∀ᵐ x ∂volume.restrict U, ‖(f i).grad x j‖ ≤ ‖J x‖) →
      let p (x : Vec d) := fun i => (f i).toFun x - volumeAverage U (f i).toFun
      normalizedL2On U (fun x => ‖HilbertVec.ofVec (p x)‖) ≤ C * r * normalizedL2On U J := by
  obtain ⟨C, hC, h⟩ := exists_omission_hessian_poincare d
  refine ⟨Real.sqrt ((d : ℝ) + 1) * C, by positivity, ?_⟩
  intro z r hr U f J hJ hDom p
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by
    change volume (openCube z r) ≠ ⊤
    rw [Classical.volume_openCube_side z hr]
    exact ENNReal.ofReal_ne_top)
  have hp (i : Fin d) : MemLp (fun x => p x i) 2 (volume.restrict U) :=
    (f i).memL2.sub (memLp_const (volumeAverage U (f i).toFun))
  have hsquare (g : Vec d → ℝ) :
      normalizedL2On U g ^ 2 = volumeAverage U (fun x => g x ^ 2) := by
    unfold normalizedL2On
    exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ => sq_nonneg _))
  have hpSq (i : Fin d) : Integrable (fun x => p x i ^ 2) (volume.restrict U) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hp i).aestronglyMeasurable).mp (hp i)
  have heq : normalizedL2On U (fun x => ‖HilbertVec.ofVec (p x)‖) ^ 2 =
      ∑ i, normalizedL2On U (fun x => p x i) ^ 2 := by
    simp only [hsquare, HilbertVec.norm_sq_eq_vecDot, vecDot, ← pow_two]
    unfold volumeAverage
    rw [← Finset.mul_sum, integral_finsetSum _ (fun i _ => hpSq i)]
  let A := C * r * normalizedL2On U J
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC.le hr.le) (normalizedL2On_nonneg _ _)
  have hpbound (i : Fin d) : normalizedL2On U (fun x => p x i) ^ 2 ≤ A ^ 2 :=
    (sq_le_sq₀ (normalizedL2On_nonneg _ _) hA).mpr (h z r hr (f i) J hJ (hDom i))
  have hsum : ∑ i, normalizedL2On U (fun x => p x i) ^ 2 ≤ ((d : ℝ) + 1) * A ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, A ^ 2 := Finset.sum_le_sum fun i _ => hpbound i
      _ = (d : ℝ) * A ^ 2 := by simp
      _ ≤ _ := by nlinarith [sq_nonneg A]
  have hb : 0 ≤ Real.sqrt ((d : ℝ) + 1) * C * r * normalizedL2On U J :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC.le) hr.le) (normalizedL2On_nonneg _ _)
  apply (sq_le_sq₀ (normalizedL2On_nonneg _ _) hb).mp
  rw [heq]
  refine hsum.trans_eq ?_
  rw [show Real.sqrt ((d : ℝ) + 1) * C * r * normalizedL2On U J =
      Real.sqrt ((d : ℝ) + 1) * A by dsimp only [A]; ring,
    mul_pow (Real.sqrt ((d : ℝ) + 1)) A, Real.sq_sqrt (by positivity)]

end SpontaneousStochasticity.Omit
