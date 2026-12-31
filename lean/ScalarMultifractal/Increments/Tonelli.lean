module

public import ScalarMultifractal.Increments.Cells
public import ScalarMultifractal.Increments.Variation
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells

/-!
# Mean increments over cubes of displacements

`sections/06-pressure.tex:176-178`. `incMean u p t = ⨍_{z ∈ □_t} ∫_{A_*} |u(x+z) - u(x)|^p dx dz` replaces the mean
over the Euclidean ball `B_r`, with which it is comparable. It is at most a constant times `∑_I |I| (osc_I u)^p`, and
by Tonelli's theorem it controls the double increments on the cubes `c_y + □_s` around small cells of `A_*`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- `∫_{A_*} |u(x+z) - u(x)|^p dx`. -/
@[expose] noncomputable def incAt (u : Vec d → ℝ) (p : ℝ) (z : Vec d) : ℝ≥0∞ :=
  ∫⁻ x in cube 0 (-2), ENNReal.ofReal |u (x + z) - u x| ^ p

/-- `⨍_{z ∈ □_t} ∫_{A_*} |u(x+z) - u(x)|^p dx dz`. -/
@[expose] noncomputable def incMean (u : Vec d → ℝ) (p : ℝ) (t : ℤ) : ℝ≥0∞ :=
  (volume (cube (0 : Vec d) t))⁻¹ * ∫⁻ z in cube 0 t, incAt u p z

private theorem measurable_incr {u : Vec d → ℝ} (hu : Continuous u) (p : ℝ) {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {f g : α → Vec d} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun a ↦ ENNReal.ofReal |u (f a) - u (g a)| ^ p := by
  have h : Continuous fun a ↦ |u (f a) - u (g a)| := by fun_prop
  exact (ENNReal.measurable_ofReal.comp h.measurable).pow_const p

/-- **The upper bound of the increments** (`sections/06-pressure.tex:176`). -/
theorem incMean_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) {t : ℤ} (ht : t ≤ -2) :
    incMean u p t ≤ coverConst d p * oscSum u p (-1) t := by
  have h3 : (0 : ℝ) < 3 ^ t := by positivity
  have hE : ∀ x ∈ cube (0 : Vec d) (-2), cube x t ⊆ cube 0 (-1) := fun x hx ↦ by
    rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm] at hx
    refine cube_subset_cube_of_norm ?_
    have h1 : (3 : ℝ) ^ t ≤ 3 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) ht
    norm_num at hx h1 ⊢
    linarith
  have key : ∀ z ∈ cube (0 : Vec d) t, incAt u p z ≤ coverConst d p * oscSum u p (-1) t := fun z hz ↦ by
    refine le_trans (setLIntegral_mono' (measurableSet_cube _ _) fun x _ ↦ ENNReal.rpow_le_rpow ?_ (by linarith))
      (lintegral_ediam_rpow_le hu hp (by omega) (measurableSet_cube _ _) hE)
    rw [← Real.dist_eq, ← edist_dist]
    rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm, sub_zero] at hz
    refine Metric.edist_le_ediam_of_mem ⟨x + z, ?_, rfl⟩ ⟨x, ?_, rfl⟩ <;>
      rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm]
    · rwa [add_sub_cancel_left]
    · rw [sub_self, norm_zero]; positivity
  calc incMean u p t ≤ (volume (cube (0 : Vec d) t))⁻¹ * ∫⁻ _ in cube (0 : Vec d) t, coverConst d p * oscSum u p (-1) t :=
        mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_cube _ _) key)
    _ = _ := by
        rw [setLIntegral_const, mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne, mul_one]

/-- The integral over a cube centred at `x`, as an integral over displacements. -/
private theorem setLIntegral_cube_eq (x : Vec d) (t : ℤ) (f : Vec d → ℝ≥0∞) :
    ∫⁻ y in cube x t, f y = ∫⁻ a in cube 0 t, f (x + a) := by
  have h := (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft x) f
    (cube x t)
  rw [← h]
  congr 2
  ext a
  simp [IntermittentField.Dimension.cube_eq_ball]

/-- Tonelli's theorem for the double increments on the moving cubes `x + □_t`, `x ∈ E`. -/
private theorem lintegral_pair_le {u : Vec d → ℝ} (hu : Continuous u) (p : ℝ) {t : ℤ} {E : Set (Vec d)}
    (hE : ∀ x ∈ E, cube x t ⊆ cube 0 (-2)) :
    ∫⁻ x in E, ∫⁻ y in cube x t, ∫⁻ y' in cube x t, ENNReal.ofReal |u y - u y'| ^ p ≤
      volume (cube (0 : Vec d) t) * ∫⁻ z in cube 0 (t + 1), incAt u p z := by
  have hmem {x a : Vec d} : x + a ∈ cube x t ↔ a ∈ cube (0 : Vec d) t := by
    simp [IntermittentField.Dimension.cube_eq_ball]
  -- for fixed displacements `a`, `b`
  have h1 : ∀ a ∈ cube (0 : Vec d) t, ∀ b, ∫⁻ x in E, ENNReal.ofReal |u (x + a) - u (x + b)| ^ p ≤ incAt u p (b - a) := by
    intro a ha b
    calc _ = ∫⁻ x in E, (fun x' ↦ ENNReal.ofReal |u (x' + (b - a)) - u x'| ^ p) (x + a) :=
          lintegral_congr fun x ↦ by simp only [add_add_sub_cancel, abs_sub_comm]
      _ ≤ ∫⁻ x in (fun x ↦ x + a) ⁻¹' cube 0 (-2),
          (fun x' ↦ ENNReal.ofReal |u (x' + (b - a)) - u x'| ^ p) (x + a) :=
          lintegral_mono_set fun x hx ↦ hE x hx (hmem.2 ha)
      _ = _ := (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight a)
          (fun x' ↦ ENNReal.ofReal |u (x' + (b - a)) - u x'| ^ p) (cube 0 (-2))
  have h2 : ∀ a ∈ cube (0 : Vec d) t, ∫⁻ b in cube (0 : Vec d) t, incAt u p (b - a) ≤
      ∫⁻ z in cube 0 (t + 1), incAt u p z := by
    intro a ha
    rw [← (measurePreserving_sub_right volume a).setLIntegral_comp_preimage_emb (measurableEmbedding_subRight a)
      (incAt u p) (cube 0 (t + 1))]
    refine lintegral_mono_set fun b hb ↦ ?_
    have h3 : (3 : ℝ) ^ (t + 1) = 3 ^ t * 3 := zpow_add_one₀ (by norm_num) t
    have h3' : (0 : ℝ) < 3 ^ t := by positivity
    rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm, sub_zero] at ha hb
    rw [Set.mem_preimage, IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm, sub_zero]
    linarith [norm_sub_le b a]
  have m1 : Measurable fun q : (Vec d × Vec d) × Vec d ↦ ENNReal.ofReal |u (q.1.1 + q.1.2) - u (q.1.1 + q.2)| ^ p :=
    measurable_incr hu p (by fun_prop) (by fun_prop)
  calc _ = ∫⁻ x in E, ∫⁻ a in cube (0 : Vec d) t, ∫⁻ b in cube (0 : Vec d) t, ENNReal.ofReal |u (x + a) - u (x + b)| ^ p := by
        refine lintegral_congr fun x ↦ ?_
        rw [setLIntegral_cube_eq]
        exact lintegral_congr fun a ↦ setLIntegral_cube_eq x t _
    _ = ∫⁻ a in cube (0 : Vec d) t, ∫⁻ x in E, ∫⁻ b in cube (0 : Vec d) t, ENNReal.ofReal |u (x + a) - u (x + b)| ^ p :=
        lintegral_lintegral_swap m1.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ a in cube (0 : Vec d) t, ∫⁻ b in cube (0 : Vec d) t, ∫⁻ x in E, ENNReal.ofReal |u (x + a) - u (x + b)| ^ p := by
        refine lintegral_congr fun a ↦ lintegral_lintegral_swap ?_
        exact (measurable_incr hu p (f := fun q : Vec d × Vec d ↦ q.1 + a) (g := fun q ↦ q.1 + q.2)
          (by fun_prop) (by fun_prop)).aemeasurable
    _ ≤ ∫⁻ _ in cube (0 : Vec d) t, ∫⁻ z in cube 0 (t + 1), incAt u p z :=
        setLIntegral_mono' (measurableSet_cube _ _) fun a ha ↦ (lintegral_mono fun b ↦ h1 a ha b).trans (h2 a ha)
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- **The double increments on the enlarged cells** (`sections/06-pressure.tex:178`): `∑_y |I_y| ⨍⨍ |u(a) - u(b)|^p` over
the cubes `c_y + □_s` is at most `27^d` times the mean increment over `□_{s+2}`. -/
theorem sum_pairMean_le {u : Vec d → ℝ} (hu : Continuous u) (p : ℝ) {n s : ℤ} (hs : n ≤ s) (S : Finset (Fin d → ℤ))
    (hS : ∀ y ∈ S, cube (latticePt n y) (s + 2) ⊆ cube 0 (-2)) :
    ∑ y ∈ S, volume (cube (latticePt n y) n) * pairMean u p (cube (latticePt n y) s) ≤ 27 ^ d * incMean u p (s + 2) := by
  set V := volume (cube (0 : Vec d) s) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have h1 := (sum_volume_mul_le_lintegral S
    (fun y ↦ ∫⁻ a in cube (latticePt n y) s, ∫⁻ b in cube (latticePt n y) s, ENNReal.ofReal |u a - u b| ^ p)
    (fun x ↦ ∫⁻ a in cube x (s + 1), ∫⁻ b in cube x (s + 1), ENNReal.ofReal |u a - u b| ^ p) fun y _ x hx ↦ by
      have h := (cube_subset_of_mem_cell hs hx).1
      exact (lintegral_mono fun a ↦ lintegral_mono_set h).trans (lintegral_mono_set h)).trans
    (lintegral_pair_le hu p (fun x hx ↦ by
      obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 hx
      exact (cube_subset_of_mem_cell hs hx).2.trans (hS y hy)))
  have hv1 : volume (cube (0 : Vec d) (s + 1)) = 3 ^ d * V := volume_cube_succ _ _ _
  have hv2 : volume (cube (0 : Vec d) (s + 2)) = 9 ^ d * V := by
    rw [show s + 2 = s + 1 + 1 by ring, volume_cube_succ _ 0, hv1, ← mul_assoc, ← mul_pow]; norm_num
  rw [show s + 1 + 1 = s + 2 by ring, hv1] at h1
  calc _ = V⁻¹ * V⁻¹ * ∑ y ∈ S, volume (cube (latticePt n y) n) *
        ∫⁻ a in cube (latticePt n y) s, ∫⁻ b in cube (latticePt n y) s, ENNReal.ofReal |u a - u b| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pairMean, volume_cube_eq (latticePt n y) 0 s]
        ring
    _ ≤ V⁻¹ * V⁻¹ * (3 ^ d * V * ∫⁻ z in cube 0 (s + 2), incAt u p z) := mul_le_mul' le_rfl h1
    _ = 3 ^ d * V⁻¹ * ∫⁻ z in cube 0 (s + 2), incAt u p z := by
        rw [show V⁻¹ * V⁻¹ * (3 ^ d * V * ∫⁻ z in cube 0 (s + 2), incAt u p z) =
          3 ^ d * V⁻¹ * (V⁻¹ * V) * ∫⁻ z in cube 0 (s + 2), incAt u p z by ring, ENNReal.inv_mul_cancel hV0 hVt, mul_one]
    _ = 27 ^ d * incMean u p (s + 2) := by
        rw [incMean, hv2, ENNReal.mul_inv (.inr hVt) (.inr hV0), show (27 : ℝ≥0∞) = 3 * 9 by norm_num, mul_pow]
        rw [show (3 : ℝ≥0∞) ^ d * 9 ^ d * ((9 ^ d)⁻¹ * V⁻¹ * ∫⁻ z in cube 0 (s + 2), incAt u p z) =
          3 ^ d * (9 ^ d * (9 ^ d)⁻¹) * V⁻¹ * ∫⁻ z in cube 0 (s + 2), incAt u p z by ring,
          ENNReal.mul_inv_cancel (by positivity) (by finiteness), mul_one]

/-- **The lower bound of the increments and of the oscillations**, for one function: with `σ_y` the normalized `L²`
deviation of `u` from its mean on `c_y + □_s`, `∑_y |I_y| σ_y^p` is controlled by the oscillations on the cells of `A_*` of
scale `s + 1`, and by them and the mean increments over `□_{s+2}`. -/
theorem sum_deviation_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) {n s : ℤ} (hs : n ≤ s) (hs2 : s + 1 ≤ -2)
    (S : Finset (Fin d → ℤ)) (hS : ∀ y ∈ S, cube (latticePt n y) (s + 2) ⊆ cube 0 (-2)) :
    ∑ y ∈ S, volume (cube (latticePt n y) n) * ENNReal.ofReal (normalizedL2On (cube (latticePt n y) s)
        fun x ↦ u x - volumeAverage (cube (latticePt n y) s) u) ^ p ≤
      (coverConst d p * oscSum u p (-2) (s + 1)) ^ (1 - min 1 (p / 2)) * (27 ^ d * incMean u p (s + 2)) ^ min 1 (p / 2) :=
  (sum_normalizedL2On_rpow_le hu (by linarith) S _ s _).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow (sum_ediam_enlarged_le hu hp hs hs2 S hS) (sub_nonneg.2 (min_le_left _ _)))
      (ENNReal.rpow_le_rpow (sum_pairMean_le hu p hs S hS) (le_min zero_le_one (by linarith))))

end ScalarMultifractal.Increments
