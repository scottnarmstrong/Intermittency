module

public import IntermittentField.Frozen.Defs.sphereProb
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Moments.Variance

/-!
# The second moments of the uniform measure on the sphere

`σ = sphereProb d` is invariant under the linear isometries of `ℝ^d`, hence `∫ ξ_a ξ_b dσ = δ_{ab}/d`
and `(tr Y)^2 ≤ d^2 ∫ (ξ·Yξ)^2 dσ` (Jensen), the sphere average used in `𝒟_q` at `q = 2`
(`sections/08-exponents.tex:312`, "Jensen's inequality").
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace IntermittentField.Dimension

variable {d : ℕ}

/-- The Euclidean unit sphere. -/
abbrev USphere (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1


/-- The restriction of a linear isometry to the sphere. -/
@[expose] def sphereMap (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    USphere d → USphere d := fun y => ⟨L y.1, by simp⟩

theorem continuous_sphereMap (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (sphereMap L) :=
  Continuous.subtype_mk (L.continuous.comp continuous_subtype_val) _

private theorem toSphere_map (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (sphereMap L) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  refine Measure.ext fun s hs => ?_
  have hf : Measurable (sphereMap L) := (continuous_sphereMap L).measurable
  rw [Measure.map_apply hf hs, Measure.toSphere_apply' _ (hf hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : USphere d → EuclideanSpace ℝ (Fin d)) '' (sphereMap L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : USphere d → EuclideanSpace ℝ (Fin d)) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t, ht, _, ⟨sphereMap L y, hy, rfl⟩, by simp [sphereMap]⟩
    · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hx⟩
      refine ⟨t, ht, L.symm z.1, ⟨⟨L.symm z.1, by simp⟩, ?_, rfl⟩, ?_⟩
      · have : sphereMap L ⟨L.symm z.1, by simp⟩ = z := Subtype.ext (by simp [sphereMap])
        rwa [this]
      · apply L.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hx]
  rw [hset]
  exact (L.measurePreserving).measure_preimage_emb L.toHomeomorph.measurableEmbedding _

theorem sphereProb_map (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (sphereProb d).map (sphereMap L) = sphereProb d := by
  unfold sphereProb
  rw [Measure.map_smul, toSphere_map]
  exact (continuous_sphereMap L).aemeasurable

theorem integral_comp_sphereMap (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {g : USphere d → ℝ} (hg : Continuous g) :
    ∫ ξ, g (sphereMap L ξ) ∂sphereProb d = ∫ ξ, g ξ ∂sphereProb d := by
  rw [← integral_map (continuous_sphereMap L).aemeasurable (by rw [sphereProb_map]; exact hg.aestronglyMeasurable),
    sphereProb_map]

theorem isProbabilityMeasure_sphereProb (hd : 0 < d) : IsProbabilityMeasure (sphereProb d) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  refine ⟨?_⟩
  unfold sphereProb
  rw [Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ?_
  · exact fun h => Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Measure.measure_univ_eq_zero.1 h)
  · rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by simp) (measure_ball_lt_top).ne

private theorem continuous_coord (i : Fin d) : Continuous fun ξ : USphere d => ξ.1 i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtype_val)

private noncomputable def flipL (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k : Fin d => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem flipL_apply (i k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    flipL i x k = if k = i then -x k else x k := by
  unfold flipL
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : k = i <;> simp [h]

private noncomputable def swapL (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private theorem swapL_apply (i j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    swapL i j x k = x (Equiv.swap i j k) := by
  unfold swapL
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp

private theorem integrable_coord_mul (hd : 0 < d) (i j : Fin d) :
    Integrable (fun ξ : USphere d => ξ.1 i * ξ.1 j) (sphereProb d) := by
  have := isProbabilityMeasure_sphereProb hd
  exact ((continuous_coord i).mul (continuous_coord j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integral_coord_off {i j : Fin d} (hij : i ≠ j) :
    ∫ ξ : USphere d, ξ.1 i * ξ.1 j ∂sphereProb d = 0 := by
  have h := integral_comp_sphereMap (flipL i)
    (g := fun ξ : USphere d => ξ.1 i * ξ.1 j) ((continuous_coord i).mul (continuous_coord j))
  have e : ∀ ξ : USphere d, (sphereMap (flipL i) ξ).1 i * (sphereMap (flipL i) ξ).1 j =
      -(ξ.1 i * ξ.1 j) := fun ξ => by
    simp [sphereMap, flipL_apply, hij.symm]
  simp_rw [e, integral_neg] at h
  linarith

private theorem integral_coord_swap (i j : Fin d) :
    ∫ ξ : USphere d, ξ.1 j * ξ.1 j ∂sphereProb d = ∫ ξ : USphere d, ξ.1 i * ξ.1 i ∂sphereProb d := by
  have h := integral_comp_sphereMap (swapL i j)
    (g := fun ξ : USphere d => ξ.1 i * ξ.1 i) ((continuous_coord i).mul (continuous_coord i))
  simp only [sphereMap, swapL_apply, Equiv.swap_apply_left] at h
  exact h

/-- `∫ ξ_i ξ_j dσ = δ_{ij} / d`. -/
theorem integral_coord_mul (hd : 0 < d) (i j : Fin d) :
    ∫ ξ : USphere d, ξ.1 i * ξ.1 j ∂sphereProb d = if i = j then (d : ℝ)⁻¹ else 0 := by
  have hP := isProbabilityMeasure_sphereProb hd
  by_cases hij : i = j
  · subst hij
    have hsum : ∫ ξ : USphere d, ∑ k : Fin d, ξ.1 k * ξ.1 k ∂sphereProb d = 1 := by
      have : ∀ ξ : USphere d, ∑ k : Fin d, ξ.1 k * ξ.1 k = 1 := fun ξ => by
        have h1 := EuclideanSpace.real_norm_sq_eq ξ.1
        rw [mem_sphere_zero_iff_norm.1 ξ.2] at h1
        simpa [sq] using h1.symm
      simp [this]
    rw [integral_finsetSum _ fun k _ => integrable_coord_mul hd k k] at hsum
    simp_rw [integral_coord_swap i] at hsum
    have hd' : (d : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [↓reduceIte]
    exact eq_inv_of_mul_eq_one_right hsum
  · simp [hij, integral_coord_off hij]

/-- Jensen on the sphere for a continuous function. -/
theorem sq_integral_le (hd : 0 < d) {g : USphere d → ℝ} (hg : Continuous g) :
    (∫ ξ, g ξ ∂sphereProb d) ^ 2 ≤ ∫ ξ, g ξ ^ 2 ∂sphereProb d := by
  have hP := isProbabilityMeasure_sphereProb hd
  have hm : MemLp g 2 (sphereProb d) :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ProbabilityTheory.variance_nonneg g (sphereProb d)
  rw [ProbabilityTheory.variance_eq_sub hm] at h
  simpa using h

/-- `(tr B)^2 ≤ d^2 ∫ (ξ·Bξ)^2 dσ`, in the form of the integrand of `𝒟_2`. -/
theorem trace_sq_le (hd : 0 < d) (B : Mat d) :
    (Matrix.trace B) ^ 2 ≤ (d : ℝ) ^ 2 * ∫ ξ : USphere d,
      vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
        (matVecMul B (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ (2 : ℝ) ∂sphereProb d := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin d → Fin d → ℝ, Matrix.of a = B := ⟨B, rfl⟩
  have e : ∀ ξ : USphere d, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
        (matVecMul (Matrix.of a) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ (2 : ℝ) =
      (∑ i, ∑ j, a i j * (ξ.1 i * ξ.1 j)) ^ 2 := fun ξ => by
    rw [Real.rpow_two]
    congr 1
    simp only [vecDot, matVecMul, Finset.mul_sum, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  have hcont : Continuous fun ξ : USphere d => ∑ i, ∑ j, a i j * (ξ.1 i * ξ.1 j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_coord i).mul (continuous_coord j))
  have h1 : ∫ ξ : USphere d, ∑ i, ∑ j, a i j * (ξ.1 i * ξ.1 j) ∂sphereProb d =
      (∑ i, a i i) / d := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_coord_mul hd i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ => (integrable_coord_mul hd _ j).const_mul _,
      integral_const_mul, integral_coord_mul hd]
    rw [div_eq_inv_mul, Finset.mul_sum]
    simp [mul_comm]
  have h2 := sq_integral_le hd hcont
  rw [h1] at h2
  have hd' : (d : ℝ) ≠ 0 := by positivity
  calc (Matrix.of a).trace ^ 2 = (d : ℝ) ^ 2 * ((∑ i, a i i) / d) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]; field_simp
    _ ≤ _ := by gcongr

end IntermittentField.Dimension
