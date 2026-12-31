module

public import Homogenization.Besov.Duality.Definitions
public import Homogenization.Sobolev.W1p.BasicLemmas
public import Homogenization.Sobolev.Foundations.CubeBesovPoincare.W12Embedding
import Homogenization.Deterministic.CoarseCaccioppoli.SingleCubeToRaw.HarmonicScalarControls

/-!
# The finite multiscale pairing used for the fresh potential

Expand the forcing into its projection at the shell scale and its remainder.
The projection pairs with the increments of the gradient means. The remainder
pairs with the oscillation of the gradient at the shell scale.
-/

public section

open MeasureTheory Homogenization Real
open scoped ENNReal

namespace AnomalousScaling.Block.Potential

private theorem depthOscillation_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (u : W1pFunction (openCubeSet Q) 2) (n : ℕ) :
    √(cubeBesovDepthAverage Q 2 u.toFun n) ≤
      (3 : ℝ) ^ (Q.scale - (n : ℤ)) * (cubeBesovW12EmbeddingConstant d *
        cubeLpNorm Q 2 (fun x => euclideanNorm (u.grad x))) := by
  have h := cubeBesovPartialSeminormTop_one_two_le_normalizedW1pSeminorm Q n u
  rw [openCubeSet_normalizedW1pSeminorm_two_eq_cubeLpNorm_euclideanGrad] at h
  have hh : cubeBesovDepthSeminorm Q 1 2 u.toFun n ≤ _ := le_trans
    (Finset.le_sup'
      (f := fun j => cubeBesovDepthSeminorm Q 1 2 u.toFun j)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))) h
  rw [cubeBesovDepthSeminorm, cubeBesovDepthWeight] at hh
  norm_num [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at hh
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (Q.scale - (n : ℤ)) := by positivity
  rw [Real.rpow_neg_one, cubeScaleFactor, ← zpow_natCast, ← zpow_sub₀ (by norm_num),
    ← div_eq_inv_mul] at hh
  simpa only [mul_comm] using (div_le_iff₀ hpos).1 hh

private theorem conj_two : cubeBesovConjExponent (2 : ℝ≥0∞) = 2 := by
  simpa only [cubeBesovConjExponent] using
    (ENNReal.HolderConjugate.conjExponent_eq (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)))

private theorem residualNorm {d : ℕ} (Q : TriadicCube d) (u : Vec d → ℝ)
    (hu : MemLp u 2 (normalizedCubeMeasure Q)) (n : ℕ) :
    cubeLpNorm Q 2 (cubeProjectionResidual Q n u) = √(cubeBesovDepthAverage Q 2 u n) := by
  let r := cubeProjectionResidual Q n u
  have hr : MemLp r 2 (normalizedCubeMeasure Q) :=
    hu.sub (cubeProjection_memLp Q n 2 u)
  have hrR := fun R hR => memLp_on_descendant_of_memLp (R := R) (j := n) hR hr
  have hnorm (R : TriadicCube d) (h : MemLp r 2 (normalizedCubeMeasure R)) :
      cubeLpNorm R 2 r ^ 2 = cubeAverage R (fun x => ‖r x‖ ^ (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast] using
      cubeLpNorm_rpow_eq_cubeAverage_norm_rpow (p := 2) (f := r)
        (Q := R) (by norm_num) (by norm_num) h
  have hInt : IntegrableOn (fun x => ‖r x‖ ^ (2 : ℝ)) (cubeSet Q) volume :=
    integrableOn_of_integrable_normalizedCubeMeasure Q
      (by simpa only [ENNReal.toReal_ofNat] using
        hr.integrable_norm_rpow (by norm_num) (by norm_num))
  rw [cubeBesovDepthAverage_eq_descendantsAverage_projectionResidual]
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast]
  change cubeLpNorm Q 2 r = √(descendantsAverage Q n (fun R => cubeLpNorm R 2 r ^ 2))
  rw [show descendantsAverage Q n (fun R => cubeLpNorm R 2 r ^ 2) =
      descendantsAverage Q n (fun R => cubeAverage R (fun x => ‖r x‖ ^ (2 : ℝ))) by
    unfold descendantsAverage
    apply congrArg (fun t : ℝ => ((descendantsAtDepth Q n).card : ℝ)⁻¹ * t)
    exact Finset.sum_congr rfl fun R hR => hnorm R (hrR R hR)]
  rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q n _ hInt, ← hnorm Q hr,
    Real.sqrt_sq (cubeLpNorm_nonneg Q 2 r)]

/-- Finite pairing bound on a cube against a mean-zero Sobolev test. The depth
`n` is the finest scale retained for the forcing averages. -/
theorem abs_cubeAverage_mul_le_multiscale {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (u : W1pFunction (openCubeSet Q) 2) (hu0 : cubeAverage Q u.toFun = 0)
    (g : Vec d → ℝ) (hg : MemLp g 2 (normalizedCubeMeasure Q)) (n : ℕ) :
    |cubeAverage Q (fun x => g x * u x)| ≤
      cubeBesovW12EmbeddingConstant d * cubeLpNorm Q 2 (fun x => euclideanNorm (u.grad x)) *
        ((3 : ℝ) ^ (Q.scale - (n : ℤ)) * cubeLpNorm Q 2 g +
          ∑ j ∈ Finset.range n, (3 : ℝ) ^ (Q.scale - (j : ℤ)) *
            √(cubeBesovCircDepthAverage Q 2 g (j + 1))) := by
  have hu := memLp_normalizedCubeMeasure_of_memL2On_openCubeSet Q u.memLp
  have hfl j (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      MemLp (cubeFluctuation R u.toFun) 2 (normalizedCubeMeasure R) :=
    (memLp_on_descendant_of_memLp hR hu).sub (memLp_const _)
  have hgi := integrableOn_of_integrable_normalizedCubeMeasure (Q := Q)
    (hg.integrable (by norm_num))
  have hui := integrableOn_of_integrable_normalizedCubeMeasure (Q := Q)
    (hu.integrable (by norm_num))
  have hexpand :=
    cubeBesovPairing_projection_eq_cubeAverage_mul_cubeAverage_add_sum
      Q 2 u.toFun g n hgi (fun j _ => hfl j)
      (fun j _ R hR => cubeProjection_succ_memLp_of_mem_descendantsAtDepth _ g hR)
      (by norm_num)
  rw [hu0, zero_mul, zero_add] at hexpand
  let r := cubeProjectionResidual Q n u.toFun
  have hr : MemLp r 2 (normalizedCubeMeasure Q) :=
    hu.sub (cubeProjection_memLp Q n 2 u.toFun)
  have hsplit : cubeAverage Q (fun x => g x * u x) =
      cubeBesovPairing Q u.toFun (cubeProjection Q n g) +
        cubeAverage Q (fun x => g x * r x) := by
    rw [← cubeBesovPairing_projection_comm Q n u.toFun g hui hgi]
    unfold cubeBesovPairing
    simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
    have h₁ : Integrable (fun x => cubeProjection Q n u.toFun x * g x)
        (normalizedCubeMeasure Q) := (cubeProjection_memLp Q n 2 u.toFun).integrable_mul hg
    have h₂ : Integrable (fun x => g x * r x) (normalizedCubeMeasure Q) := hg.integrable_mul hr
    rw [← integral_add h₁ h₂]
    congr 1
    funext x
    dsimp [r, cubeProjectionResidual]
    ring
  let K := cubeBesovW12EmbeddingConstant d * cubeLpNorm Q 2 (fun x => euclideanNorm (u.grad x))
  have hres : |cubeAverage Q (fun x => g x * r x)| ≤
      K * ((3 : ℝ) ^ (Q.scale - (n : ℤ)) * cubeLpNorm Q 2 g) := by
    refine (abs_cubeAverage_mul_le_mul_cubeLpNorm_of_holderConjugate Q 2 2 _ _ hg hr).trans ?_
    rw [residualNorm Q u.toFun hu n]
    convert mul_le_mul_of_nonneg_left (depthOscillation_le Q u n)
      (cubeLpNorm_nonneg Q 2 g) using 1
    simp only [K]
    ring
  have hterm (j : ℕ) :
      |cubeAverage Q (fun x => cubeProjection Q (j + 1) g x *
        cubeProjectionResidual Q j u.toFun x)| ≤
        K * ((3 : ℝ) ^ (Q.scale - (j : ℤ)) * √(cubeBesovCircDepthAverage Q 2 g (j + 1))) := by
    have h := abs_cubeAverage_mul_projection_succ_projectionResidual_le_mul_cubeBesovCircDepthAverage
      Q 2 u.toFun g j (by norm_num) (by norm_num) (by norm_num)
      (by rw [conj_two]; norm_num) (hfl j)
      (fun R hR => cubeProjection_succ_memLp_of_mem_descendantsAtDepth _ g hR)
    simp only [conj_two, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h
    refine h.trans ?_
    convert mul_le_mul_of_nonneg_left (depthOscillation_le Q u j) (Real.sqrt_nonneg _) using 1
    simp only [K]
    ring
  rw [hsplit, hexpand, mul_add, Finset.mul_sum]
  exact (abs_add_le ..).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => hterm j)) hres |>.trans
    (by rw [add_comm]))

end AnomalousScaling.Block.Potential
