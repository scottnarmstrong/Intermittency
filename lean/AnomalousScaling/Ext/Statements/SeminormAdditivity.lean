module

public import AnomalousScaling.Ext.Statements.FractionalMorrey
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
public import Homogenization.Sobolev.W1p.Definitions
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Mathlib.Analysis.MeanInequalities

/-!
# Superadditivity of `[·]_{W^{s,p}}` over the subcubes

Display (C.10) of ABK26 on the printed ranges `s ∈ (0, 1]` and `p ∈ [1, ∞)`, for scalar functions.
The subcubes of side `3^n` of a cube of side `3^m` are the triadic descendants of the depth
`j = m - n`. For `s = 1` the seminorm `[f]_{W^{1,p}}` is the normalized `L^p` norm of the weak
gradient (ABK26, Section 1), and (C.10) is an equality; the Gagliardo integral with `s = 1` is
infinite for every nonconstant smooth function.

The first part collects the elementary properties of `descendantsENNAverage`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-! ### Averages over the descendants -/

theorem descendantsENNAverage_mono {Q : TriadicCube d} {j : ℕ} {F G : TriadicCube d → ℝ≥0∞}
    (h : ∀ R ∈ descendantsAtDepth Q j, F R ≤ G R) :
    descendantsENNAverage Q j F ≤ descendantsENNAverage Q j G := by
  unfold descendantsENNAverage
  gcongr with R hR
  exact h R hR

theorem descendantsENNAverage_add (Q : TriadicCube d) (j : ℕ) (F G : TriadicCube d → ℝ≥0∞) :
    descendantsENNAverage Q j (fun R ↦ F R + G R) =
      descendantsENNAverage Q j F + descendantsENNAverage Q j G := by
  simp only [descendantsENNAverage, Finset.sum_add_distrib, mul_add]

theorem descendantsENNAverage_mul_left (Q : TriadicCube d) (j : ℕ) (c : ℝ≥0∞)
    (F : TriadicCube d → ℝ≥0∞) :
    descendantsENNAverage Q j (fun R ↦ c * F R) = c * descendantsENNAverage Q j F := by
  simp only [descendantsENNAverage, ← Finset.mul_sum]
  ring

/-- A term is finite if the average is finite. -/
theorem ne_top_of_descendantsENNAverage_ne_top {Q R : TriadicCube d} {j : ℕ}
    {F : TriadicCube d → ℝ≥0∞} (h : descendantsENNAverage Q j F ≠ ∞)
    (hR : R ∈ descendantsAtDepth Q j) : F R ≠ ∞ := by
  intro hF
  refine h ?_
  rw [descendantsENNAverage, ENNReal.sum_eq_top.2 ⟨R, hR, hF⟩, ENNReal.mul_top]
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

theorem descendantsENNAverage_minkowski (Q : TriadicCube d) (j : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (F G : TriadicCube d → ℝ≥0∞) :
    descendantsENNAverage Q j (fun R ↦ (F R + G R) ^ p) ^ (1 / p) ≤
      descendantsENNAverage Q j (fun R ↦ F R ^ p) ^ (1 / p) +
        descendantsENNAverage Q j (fun R ↦ G R ^ p) ^ (1 / p) := by
  have h0 : 0 ≤ 1 / p := by positivity
  simp only [descendantsENNAverage, ENNReal.mul_rpow_of_nonneg _ _ h0, ← mul_add]
  gcongr
  exact ENNReal.Lp_add_le _ _ _ hp

theorem descendantsENNAverage_holder (Q : TriadicCube d) (j : ℕ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (F G : TriadicCube d → ℝ≥0∞) :
    descendantsENNAverage Q j (fun R ↦ F R * G R) ≤
      descendantsENNAverage Q j (fun R ↦ F R ^ p) ^ (1 / p) *
        descendantsENNAverage Q j (fun R ↦ G R ^ q) ^ (1 / q) := by
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.2 hpq.nonneg
  have hq0 : 0 ≤ 1 / q := one_div_nonneg.2 hpq.symm.nonneg
  set c : ℝ≥0∞ := ((descendantsAtDepth Q j).card : ℝ≥0∞)⁻¹ with hc
  have hw : c = c ^ (1 / p) * c ^ (1 / q) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hp0 hq0, one_div, one_div, hpq.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  simp only [descendantsENNAverage, ← hc, ENNReal.mul_rpow_of_nonneg _ _ hp0,
    ENNReal.mul_rpow_of_nonneg _ _ hq0]
  calc c * ∑ R ∈ descendantsAtDepth Q j, F R * G R
      ≤ c * ((∑ R ∈ descendantsAtDepth Q j, F R ^ p) ^ (1 / p) *
          (∑ R ∈ descendantsAtDepth Q j, G R ^ q) ^ (1 / q)) := by
        gcongr
        exact ENNReal.inner_le_Lp_mul_Lq _ F G hpq
    _ = _ := by
        nth_rw 1 [hw]
        ring

theorem aestronglyMeasurable_descendant {Q R : TriadicCube d} {j : ℕ}
    (hR : R ∈ descendantsAtDepth Q j) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (cubeSet Q))) :
    AEStronglyMeasurable f (normalizedCubeMeasure R) :=
  (hf.mono_measure (Measure.restrict_mono (cubeSet_subset_of_mem_descendantsAtDepth hR)
    le_rfl)).smul_measure _

/-- The normalized `L^p` norms to the power `p` are additive. -/
theorem descendantsENNAverage_eLpNorm_rpow (Q : TriadicCube d) (j : ℕ) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (cubeSet Q))) :
    descendantsENNAverage Q j (fun R ↦ eLpNorm f q (normalizedCubeMeasure R) ^ q.toReal) =
      eLpNorm f q (normalizedCubeMeasure Q) ^ q.toReal := by
  have hpos := ENNReal.toReal_pos hq0 hq
  have hpow : ∀ R : TriadicCube d, AEStronglyMeasurable f (normalizedCubeMeasure R) →
      eLpNorm f q (normalizedCubeMeasure R) ^ q.toReal =
        ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂normalizedCubeMeasure R := fun R hR ↦ by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq hR, ← ENNReal.rpow_mul,
      one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
  rw [hpow Q (hf.smul_measure _), ← descendantsENNAverage_lintegral_normalizedCubeMeasure_eq Q j]
  exact le_antisymm
    (descendantsENNAverage_mono fun R hR ↦ (hpow R (aestronglyMeasurable_descendant hR hf)).le)
    (descendantsENNAverage_mono fun R hR ↦ (hpow R (aestronglyMeasurable_descendant hR hf)).ge)

/-- (C.10) for the Gagliardo seminorm. -/
theorem descendantsENNAverage_fractionalESeminorm_rpow_le (Q : TriadicCube d) (j : ℕ) (s : ℝ)
    {p : ℝ} (hp : 0 < p) (f : Vec d → ℝ) :
    descendantsENNAverage Q j (fun R ↦ fractionalESeminorm R s p f ^ p) ≤
      fractionalESeminorm Q s p f ^ p := by
  set F : Vec d × Vec d → ℝ≥0∞ := fun z ↦
    ‖f z.1 - f z.2‖ₑ ^ p * ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p)) with hF
  set D := descendantsAtDepth Q j with hD
  have hpow : ∀ R : TriadicCube d, fractionalESeminorm R s p f ^ p =
      ENNReal.ofReal (cubeVolume R)⁻¹ *
        ∫⁻ z in cubeSet R ×ˢ cubeSet R, F z ∂(volume.prod volume) := fun R ↦ by
    rw [fractionalESeminorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      Gagliardo.lintegral_gagliardoCubeMeasure_eq]
  have hc : (0 : ℝ) < D.card := Nat.cast_pos.2 (descendantsAtDepth_nonempty Q j).card_pos
  have hvol : ∀ R ∈ D, (D.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (cubeVolume R)⁻¹ =
      ENNReal.ofReal (cubeVolume Q)⁻¹ := fun R hR ↦ by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← mul_inv,
      ← cubeVolume_eq_card_mul_cubeVolume_of_mem_descendantsAtDepth hR]
  have hdisj : (D : Set (TriadicCube d)).PairwiseDisjoint fun R ↦ cubeSet R ×ˢ cubeSet R :=
    fun R hR R' hR' hne ↦ Set.disjoint_prod.2
      (Or.inl (pairwiseDisjoint_descendantsAtDepth Q j hR hR' hne))
  simp only [hpow, descendantsENNAverage, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_congr rfl fun R hR ↦ by rw [hvol R hR], ← Finset.mul_sum,
    ← lintegral_biUnion_finset hdisj fun R _ ↦ (measurableSet_cubeSet R).prod
      (measurableSet_cubeSet R)]
  gcongr
  exact Set.iUnion₂_subset fun R hR ↦ Set.prod_mono
    (cubeSet_subset_of_mem_descendantsAtDepth hR) (cubeSet_subset_of_mem_descendantsAtDepth hR)

/-- **ABK26, (C.10)**, for `s ∈ (0, 1]` and `p ∈ [1, ∞)`. For `s < 1` the seminorm is the one of
Gagliardo and `f` is arbitrary (both sides may be infinite). For `s = 1` the seminorm is the
normalized norm of the weak gradient, and the two sides are equal. -/
theorem descendantsENNAverage_seminorm_rpow_le (Q : TriadicCube d) (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (∀ s : ℝ, 0 < s → s < 1 → ∀ f : Vec d → ℝ,
      descendantsENNAverage Q j (fun R ↦ fractionalESeminorm R s p f ^ p) ≤
        fractionalESeminorm Q s p f ^ p) ∧
    ∀ u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p),
      descendantsENNAverage Q j (fun R ↦
        eLpNorm (fun x ↦ vecNorm (u.grad x)) (ENNReal.ofReal p) (normalizedCubeMeasure R) ^ p) =
        eLpNorm (fun x ↦ vecNorm (u.grad x)) (ENNReal.ofReal p) (normalizedCubeMeasure Q) ^ p := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun s _ _ f ↦ descendantsENNAverage_fractionalESeminorm_rpow_le Q j s hp0 f, fun u ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun x ↦ vecNorm (u.grad x)) (volume.restrict (cubeSet Q)) := by
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact (((PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin d ↦ ℝ).symm.continuous.norm).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦
          (u.gradMemLp i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have h := descendantsENNAverage_eLpNorm_rpow Q j (by simpa using hp0) ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal hp0.le] at h

end AnomalousScaling
