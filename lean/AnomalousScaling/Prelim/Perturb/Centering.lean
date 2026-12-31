module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.CoarseGraining.Definitions
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.UnitCube
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.OrderClosed

/-!
# Centering a skew field

On a convex domain the first derivative controls oscillation, and subtracting
an average over a positive-measure subset preserves skew symmetry.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_norm_derivative_le (D : Vec d →L[ℝ] Mat d) :
    ‖D‖ ≤ (d : ℝ) * matrixDerivativeNorm D := by
  refine (norm_le_sum_basisVec_apply _).trans ?_
  calc
    _ ≤ ∑ _k : Fin d, matrixDerivativeNorm D := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (pi_norm_le_iff_of_nonneg (matrixDerivativeNorm_nonneg _)).2 fun i ↦ ?_
      exact (pi_norm_le_iff_of_nonneg (matrixDerivativeNorm_nonneg _)).2
        (fun j ↦ by
          change ‖D (basisVec k) i j‖ ≤ _
          rw [Real.norm_eq_abs]
          exact abs_entry_apply_le_matrixDerivativeNorm D k i j)
    _ = _ := by simp

/-- Bounded essential suprema give the pointwise first-derivative bound. -/
theorem perturb_derivative_le_on {U : Set (Vec d)} (hU : IsOpen U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K) {D : ℝ}
    (hD : ∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D) :
    ∀ x ∈ U, matrixDerivativeNorm (fderiv ℝ K x) ≤ D := by
  obtain ⟨_, hL⟩ := hK.2.2
  have hc : ContinuousOn (fun x ↦ matrixDerivativeNorm (fderiv ℝ K x)) U :=
    continuous_matrixDerivativeNorm.comp_continuousOn hL.continuousOn
  have he := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d)))
    (f := fun x ↦ max (matrixDerivativeNorm (fderiv ℝ K x)) D) (g := fun _ ↦ D)
    (hD.mono fun _ hx ↦ max_eq_right hx) hU (fun x hx ↦ (hc x hx).max continuousWithinAt_const) continuousOn_const
  exact fun x hx ↦ (le_max_left _ _).trans_eq (he hx)

/-- Oscillation in the elementwise norm on a convex set. -/
theorem perturb_norm_sub_le {U : Set (Vec d)} (hconv : Convex ℝ U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K) {D : ℝ}
    (hD : ∀ y ∈ U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D)
    {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    ‖K x - K y‖ ≤ (d : ℝ) * D * dist x y := by
  rw [dist_eq_norm]
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hK.2.1
    (fun z hz ↦ (perturb_norm_derivative_le _).trans
      (mul_le_mul_of_nonneg_left (hD z hz) (Nat.cast_nonneg _))) hy hx

/-- A positive-measure subset average preserves the oscillation bound and the
skew constraint. -/
theorem perturb_centering {U G : Set (Vec d)} (hconv : Convex ℝ U)
    (hG : MeasurableSet G) (hvol : 0 < (volume G).toReal) (hGU : G ⊆ U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K) {D L : ℝ}
    (hD : ∀ y ∈ U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L) :
    matTranspose (volumeAverageMat G K) = -volumeAverageMat G K ∧
      ∀ x ∈ U, ‖K x - volumeAverageMat G K‖ ≤ (d : ℝ) * D * L := by
  have hfin : volume G < ∞ := lt_top_iff_ne_top.2 fun he ↦ by simp [he] at hvol
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.2 hfin.ne
  obtain ⟨y, hy⟩ : G.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.1 hn, measure_empty, ENNReal.toReal_zero] at hvol
    exact (lt_irrefl _ hvol)
  have hc : ContinuousOn K U := fun z hz ↦ (hK.2.1 z hz).continuousAt.continuousWithinAt
  have hD₀ : 0 ≤ D := (matrixDerivativeNorm_nonneg _).trans (hD y (hGU hy))
  let C := (d : ℝ) * D * L
  have hosc (x : Vec d) (hx : x ∈ U) (z : Vec d) (hz : z ∈ G) :
      ‖K z - K x‖ ≤ C :=
    (perturb_norm_sub_le hconv hK hD (hGU hz) hx).trans
      (mul_le_mul_of_nonneg_left (hdiam z (hGU hz) x hx) (by positivity))
  have hEntry (x : Vec d) (hx : x ∈ U) (z : Vec d) (hz : z ∈ G) (i j : Fin d) :
      ‖K z i j - K x i j‖ ≤ C := by
    exact (Matrix.norm_entry_le_entrywise_sup_norm (K z - K x) (i := i) (j := j)).trans
      (hosc x hx z hz)
  have hKi (i j : Fin d) : IntegrableOn (fun x ↦ K x i j) G volume := by
    apply MemLp.integrable (by simp : (1 : ℝ≥0∞) ≤ ∞)
    have hcont : ContinuousOn (fun x ↦ K x i j) G :=
      ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp_continuousOn hc).mono hGU
    refine memLp_top_of_bound (hcont.aemeasurable hG).aestronglyMeasurable
      (C + ‖K y i j‖) ?_
    filter_upwards [ae_restrict_mem hG] with x hx
    calc
      ‖K x i j‖ = ‖(K x i j - K y i j) + K y i j‖ := by rw [sub_add_cancel]
      _ ≤ C + ‖K y i j‖ := (norm_add_le ..).trans (add_le_add_left (hEntry y (hGU hy) x hx i j) _)
  constructor
  · ext i j
    change (volume G).toReal⁻¹ * ∫ x in G, K x j i =
      -((volume G).toReal⁻¹ * ∫ x in G, K x i j)
    rw [← mul_neg, ← integral_neg]
    congr 1
    exact integral_congr_ae ((ae_restrict_mem hG).mono fun x hx ↦
      congrFun (congrFun (hK.1 x (hGU hx)) i) j)
  · intro x hx
    have hC : 0 ≤ C := (norm_nonneg _).trans (hosc x hx y hy)
    refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ (pi_norm_le_iff_of_nonneg hC).2 fun j ↦ ?_
    change ‖K x i j - (volume G).toReal⁻¹ * (∫ z in G, K z i j)‖ ≤ C
    have he : (volume G).toReal⁻¹ * (∫ z in G, K z i j) - K x i j =
        (volume G).toReal⁻¹ * ∫ z in G, (K z i j - K x i j) := by
      rw [integral_sub (hKi i j) (integrable_const _), setIntegral_const, measureReal_def,
        smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]
    rw [← norm_sub_rev, he, norm_mul, norm_inv, Real.norm_of_nonneg hvol.le, inv_mul_le_iff₀ hvol,
      mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin (fun z hz ↦ hEntry x hx z hz i j)

end AnomalousScaling
