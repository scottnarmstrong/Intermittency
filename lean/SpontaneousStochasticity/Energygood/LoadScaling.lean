module

public import SpontaneousStochasticity.Energygood.LoadProduct
public import SpontaneousStochasticity.Interfaces.Energygood
import Homogenization.Sobolev.Fractional.EuclideanWspCongruence
import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.Energygood.SignedDerivative
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The fractional load at the normalization of the omitted-block estimate -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

private theorem energygood_centered_seminorm_eq {d : ℕ} (Q : TriadicCube d)
    (u : Vec d → ℝ) (i : Fin d) (c : ℝ) :
    cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two
        (fun x => (u x - c) • basisVec i) =
      cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two
        (fun x => u x • basisVec i) := by
  unfold cubeEuclideanWspESeminorm
  congr 1
  funext z
  rw [cubeEuclideanWspKernel_apply, cubeEuclideanWspKernel_apply,
    ← sub_smul, ← sub_smul]
  congr 2
  ring

private theorem energygood_load_seminorm_smul {d : ℕ} (Q : TriadicCube d)
    (g : Vec d → Vec d) {σ : ℝ} (hσ : 0 ≤ σ) :
    cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two (fun x => σ • g x) =
      ENNReal.ofReal σ * cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two g := by
  have he : cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two (fun x => σ • g x) =
      σ • cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two g := by
    funext z
    rw [cubeEuclideanWspKernel_apply, Pi.smul_apply, cubeEuclideanWspKernel_apply, ← smul_sub]
    change _ • (HilbertVec.ofVecL d) (σ • (g z.1 - g z.2)) =
      σ • (_ • (HilbertVec.ofVecL d) (g z.1 - g z.2))
    rw [map_smul, smul_comm]
  unfold cubeEuclideanWspESeminorm
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hσ]

/-- Convert the normalized centered L² seminorm on the open cube to the
normalized cube measure, including a change of almost-everywhere representative. -/
theorem block_centered_eLpNorm_eq {d : ℕ} (Q : TriadicCube d) (u : H1Function (openCubeSet Q))
    (v : Vec d → ℝ) (hv : v =ᵐ[normalizedCubeMeasure Q] fun x =>
      u x - volumeAverage (openCubeSet Q) u.toFun) :
    eLpNorm v 2 (normalizedCubeMeasure Q) = ENNReal.ofReal
      (normalizedL2On (openCubeSet Q) (fun x => u x - volumeAverage (openCubeSet Q) u.toFun)) := by
  let U := openCubeSet Q
  let w := fun x => u x - volumeAverage U u.toFun
  have hnorm : normalizedVolumeMeasureOn U = normalizedCubeMeasure Q := by
    rw [← normalizedVolumeMeasureOn_cubeSet, normalizedVolumeMeasureOn_def,
      normalizedVolumeMeasureOn_def, volume_openCubeSet_eq_volume_cubeSet,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hw : MemLp w 2 (normalizedCubeMeasure Q) := u.memL2_normalizedCubeMeasure.sub
    (memLp_const (volumeAverage U u.toFun))
  let : IsFiniteMeasure ((volume : Measure (Vec d)).restrict U) :=
    isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  have hu : MemLp u.toFun 2 (volume.restrict U) := u.memL2
  have hw' : MemLp w 2 (volume.restrict U) :=
    hu.sub (memLp_const (volumeAverage U u.toFun))
  have hpos : 0 < volume U := by
    have H : 0 < (volume U).toReal := by rw [volume_openCubeSet_toReal]; exact cubeVolume_pos Q
    exact (ENNReal.toReal_pos_iff.mp H).1
  have H := normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hpos
    (volume_openCubeSet_lt_top Q).ne hw'
  rw [hnorm] at H
  rw [eLpNorm_congr_ae hv, H, ENNReal.ofReal_toReal hw.eLpNorm_lt_top.ne]

private theorem energygood_load_scaling_weights {d : ℕ} (hd : 2 ≤ d) (k : ℤ) {η : ℝ}
    (hη : 0 ≤ η) (a e : ℝ≥0∞) :
    let r : ℝ := 3 ^ k
    let W := ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)))
    let R := radialKernelConst d ((d : ℝ) - 5 / 4)
    W * (2 * ENNReal.ofReal ((d : ℝ) ^ 2 * η / r) * a +
      2 * ENNReal.ofReal ((d : ℝ) ^ 5 * η / r ^ 2) *
        (ENNReal.ofReal (R * r ^ (5 / 4 : ℝ))) ^ ((2 : ℝ)⁻¹) * e) =
      ENNReal.ofReal (2 * (d : ℝ) ^ 2 * η) *
        (ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ))) * a) +
      ENNReal.ofReal (2 * (d : ℝ) ^ 5 * Real.sqrt R * η) *
        (ENNReal.ofReal ((3 : ℝ) ^ (-k)) * e) := by
  intro r W R
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hr : 0 < r := zpow_pos h3 _
  have hR : 0 < R := radialKernelConst_pos (by linarith)
  have he : (ENNReal.ofReal (R * r ^ (5 / 4 : ℝ))) ^ ((2 : ℝ)⁻¹) =
      ENNReal.ofReal (Real.sqrt R * r ^ (5 / 8 : ℝ)) := by
    calc
      _ = ENNReal.ofReal ((R * r ^ (5 / 4 : ℝ)) ^ ((2 : ℝ)⁻¹)) :=
        ENNReal.ofReal_rpow_of_pos (mul_pos hR (Real.rpow_pos_of_pos hr _))
      _ = _ := by
        rw [Real.mul_rpow hR.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
          Real.sqrt_eq_rpow]
        norm_num
  have hw1 : (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)) / r =
      (3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_intCast, ← Real.rpow_sub h3]
    congr 1
    ring
  have hw2 : (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)) / r ^ 2 * r ^ (5 / 8 : ℝ) = (3 : ℝ) ^ (-k) := by
    dsimp only [r]
    rw [← Real.rpow_intCast (3 : ℝ) k, ← Real.rpow_intCast (3 : ℝ) (-k),
      ← Real.rpow_mul_natCast h3.le, ← Real.rpow_mul h3.le, ← Real.rpow_sub h3, ← Real.rpow_add h3]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [mul_add, he]
  dsimp only [W]
  have hleft : ENNReal.ofReal (3 ^ ((3 / 8 : ℝ) * (k : ℝ))) *
      (2 * ENNReal.ofReal ((d : ℝ) ^ 2 * η / r) * a) =
      ENNReal.ofReal (2 * (d : ℝ) ^ 2 * η) *
        (ENNReal.ofReal (3 ^ (-(5 / 8 : ℝ) * (k : ℝ))) * a) := by
    rw [h2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← hw1]
    ring
  rw [hleft]
  congr 1
  rw [h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal (2 * (d : ℝ) ^ 5 * Real.sqrt R * η)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← hw2]
  ring

/-- Product-rule estimate in the scale normalization of sections/06-rate.tex:152. -/
theorem exists_block_load_normalized_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (i : Fin d) {η σ : ℝ}, 0 ≤ η → 0 < σ →
      let Q := originCube d k
      let U := openCubeSet Q
      let r : ℝ := (3 : ℝ) ^ k
      ∀ (u : H1Function U) (B : Vec d → Vec d), Continuous B →
      (∀ y ∈ U, ‖HilbertVec.ofVec (B y)‖ ≤ (d : ℝ) ^ 2 * η / r) →
      (∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (B x - B y)‖ ≤ (d : ℝ) ^ 5 * η / r ^ 2 * euclideanDist x y) →
      let w := fun x => u x - volumeAverage U u.toFun
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
        cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two (fun x => (σ * w x) • B x) ≤
      ENNReal.ofReal (C * η) *
        (ENNReal.ofReal ((3 : ℝ) ^ (-k) * normalizedL2On U w) +
        ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ))) *
          cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two (fun x => u x • basisVec i)) := by
  let R := radialKernelConst d ((d : ℝ) - 5 / 4)
  let C := max (2 * (d : ℝ) ^ 2) (2 * (d : ℝ) ^ 5 * Real.sqrt R)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨C, (by positivity : 0 < 2 * (d : ℝ) ^ 2).trans_le (le_max_left _ _), ?_⟩
  intro k i η σ hη hσ Q U r u B hB hsize hDiff w
  have hr : 0 < r := by dsimp [r]; positivity
  have ho : U = openCube (0 : Vec d) r := by
    change openCubeSet (originCube d k) = openCube 0 r
    rw [Composite.composite_openCubeSet_eq, energygood_origin_basePoint]
    rfl
  have hball : ∀ x ∈ U, U ⊆ Metric.ball x r := by
    rw [ho, Classical.openCube_eq_supBall 0 hr]
    intro x hx y hy
    rw [Metric.mem_ball] at hx hy ⊢
    linarith only [hx, hy, dist_triangle_right y x (0 : Vec d)]
  have hw : MemLp w 2 (normalizedCubeMeasure Q) :=
    u.memL2_normalizedCubeMeasure.sub (memLp_const (volumeAverage U u.toFun))
  let v := hw.aestronglyMeasurable.aemeasurable.mk w
  have hv : v =ᵐ[normalizedCubeMeasure Q] w := hw.aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
  have hm : Measurable v := hw.aestronglyMeasurable.aemeasurable.measurable_mk
  have He := block_load_product_seminorm_le Q i hd (L := (d : ℝ) ^ 2 * η / r)
    (H := (d : ℝ) ^ 5 * η / r ^ 2) hr (by positivity) (by positivity) hball
    v B hm hB.measurable hsize hDiff
  have hvB : (fun x => v x • B x) =ᵐ[normalizedCubeMeasure Q] fun x => w x • B x :=
    hv.mono fun x hx => congrArg (fun t : ℝ => t • B x) hx
  have hvi : (fun x => v x • basisVec i) =ᵐ[normalizedCubeMeasure Q] fun x => w x • basisVec i :=
    hv.mono fun _ hx => congrArg (fun t : ℝ => t • basisVec i) hx
  rw [cubeEuclideanWspESeminorm_congr_ae hvB, cubeEuclideanWspESeminorm_congr_ae hvi,
    energygood_centered_seminorm_eq, block_centered_eLpNorm_eq Q u v hv] at He
  simp_rw [mul_smul]
  rw [energygood_load_seminorm_smul Q _ hσ.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) * σ =
      (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)) by field_simp]
  refine (mul_le_mul_right He _).trans ?_
  rw [energygood_load_scaling_weights hd k hη, mul_add, add_comm (ENNReal.ofReal
    (C * η) * ENNReal.ofReal ((3 : ℝ) ^ (-k) * normalizedL2On U w))]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ (-k))]
  exact add_le_add
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)) _)

end SpontaneousStochasticity.Energygood
