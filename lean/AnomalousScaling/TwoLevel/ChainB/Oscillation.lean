module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.ChainB.Geometry
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The oscillations `M_l(x)` and the telescoping estimate

AZ `sections/09-two-levels.tex:173-176`: `M_l(x) = M(Ξ_l(x); φ)`, `Ξ_l(x) = (x + □_l) ∩ Ξ`, and
`(e.two.telescope)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg normalizedL2On_sq
  normalizedL2On_le_of_subset)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {z x : Vec d} {mΞ l : ℤ} {φ : Vec d → ℝ}

/-- `M_l(x) = M((x + □_l) ∩ Ξ; φ)`, the integrand of `averagedOscillation`. -/
@[expose] noncomputable def chainOsc (z : Vec d) (mΞ : ℤ) (φ : Vec d → ℝ) (l : ℤ) (x : Vec d) :
    ℝ :=
  cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ

theorem chainOsc_nonneg (z : Vec d) (mΞ : ℤ) (φ : Vec d → ℝ) (l : ℤ) (x : Vec d) :
    0 ≤ chainOsc z mΞ φ l x :=
  mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)

/-- The average of `(φ - c)²` splits at the mean. -/
theorem chain_sq_split {A : Set (Vec d)} (hA : volume A ≠ ⊤) (hpos : 0 < (volume A).toReal)
    (hφ : MemLp φ 2 (volume.restrict A)) (c : ℝ) :
    volumeAverage A (fun w ↦ (φ w - c) ^ 2) =
      volumeAverage A (fun w ↦ (φ w - volumeAverage A φ) ^ 2) +
        (volumeAverage A φ - c) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA
  have hint : ∫ w in A, φ w = (volume A).toReal * volumeAverage A φ := by
    rw [volumeAverage, mul_inv_cancel_left₀ hpos.ne']
  have key : ∀ t : ℝ, ∫ w in A, (φ w - t) ^ 2 =
      (∫ w in A, φ w ^ 2) - 2 * t * ((volume A).toReal * volumeAverage A φ) +
        (volume A).toReal * t ^ 2 := fun t ↦ by
    have h1 : Integrable (fun w ↦ φ w ^ 2) (volume.restrict A) := hφ.integrable_sq
    have h2 : Integrable (fun w ↦ 2 * t * φ w) (volume.restrict A) :=
      (hφ.integrable one_le_two).const_mul _
    have h3 : Integrable (fun w ↦ φ w ^ 2 - 2 * t * φ w) (volume.restrict A) := h1.sub h2
    have e : (fun w ↦ (φ w - t) ^ 2) = fun w ↦ φ w ^ 2 - 2 * t * φ w + t ^ 2 := by
      funext w
      ring
    rw [e, integral_add h3 (integrable_const _), integral_sub h1 h2, integral_const_mul, hint,
      setIntegral_const, measureReal_def, smul_eq_mul]
  rw [volumeAverage, volumeAverage, key, key]
  field_simp
  ring

/-- The distance from the mean of `φ` to a constant is at most `‖φ - c‖`. -/
theorem chain_abs_average_sub_le {A : Set (Vec d)} (hA : volume A ≠ ⊤)
    (hpos : 0 < (volume A).toReal) (hφ : MemLp φ 2 (volume.restrict A)) (c : ℝ) :
    |volumeAverage A φ - c| ≤ normalizedL2On A fun w ↦ φ w - c := by
  refine abs_le_of_sq_le_sq ?_ (normalizedL2On_nonneg _ _)
  rw [normalizedL2On_sq, chain_sq_split hA hpos hφ c]
  exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Volume comparison: `‖φ - (φ)_{Ξ_l(x)}‖_{L̲²(A)} ≤ K^{1/2} 3^l M_l(x)` for `A ⊆ Ξ_l(x)` with
`|Ξ_l(x)| ≤ K |A|`. -/
theorem chain_normalized_sub_le {A : Set (Vec d)} (hA : A ⊆ cube x l ∩ cube z mΞ)
    (hpos : 0 < (volume A).toReal) {K : ℝ}
    (hK : (volume (cube x l ∩ cube z mΞ)).toReal ≤ K * (volume A).toReal)
    (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) :
    normalizedL2On A (fun w ↦ φ w - volumeAverage (cube x l ∩ cube z mΞ) φ) ≤
      Real.sqrt K * ((3 : ℝ) ^ l * chainOsc z mΞ φ l x) := by
  set B := cube x l ∩ cube z mΞ with hB
  have hBfin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBfin
  have hBpos : 0 < (volume B).toReal :=
    hpos.trans_le (ENNReal.toReal_mono hBfin (measure_mono hA))
  have hφB : MemLp φ 2 (volume.restrict B) :=
    hφ.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have h1 := normalizedL2On_le_of_subset (f := fun w ↦ φ w - volumeAverage B φ) hA hBpos hpos
    (hφB.sub (memLp_const _)).integrable_sq
  refine h1.trans (mul_le_mul (Real.sqrt_le_sqrt ((div_le_iff₀ hpos).2 hK)) ?_
    (normalizedL2On_nonneg _ _) (Real.sqrt_nonneg _))
  have h2 : normalizedL2On B (fun w ↦ φ w - volumeAverage B φ) =
      (3 : ℝ) ^ min l mΞ * chainOsc z mΞ φ l x := by
    rw [chainOsc, cubeOscillation, ← hB, zpow_neg,
      mul_inv_cancel_left₀ (zpow_ne_zero _ (three_ne_zero' ℝ))]
  rw [h2]
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (min_le_left _ _))
    (chainOsc_nonneg _ _ _ _ _)

private theorem chain_sum_Ioc_succ (f : ℤ → ℝ) {a n : ℤ} (h : a ≤ n) :
    ∑ t ∈ Finset.Ioc a (n + 1), f t = (∑ t ∈ Finset.Ioc a n, f t) + f (n + 1) := by
  rw [show Finset.Ioc a (n + 1) = insert (n + 1) (Finset.Ioc a n) by
      ext t
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      lia,
    Finset.sum_insert (by simp), add_comm]

/-- **`(e.two.telescope)`** (`09:174-176`). -/
theorem chain_telescope {k i : ℤ} (hik : i ≤ k) {y : Fin d → ℤ} (hx : x ∈ cube z mΞ)
    (hmeet : (partitionSupport k y ∩ cube z mΞ).Nonempty)
    (hxy : ∀ a, |x a - (3 : ℝ) ^ k * y a| ≤ (3 : ℝ) ^ (k + 1))
    (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) :
    |volumeAverage (cube x (i + 1) ∩ cube z mΞ) φ -
        volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ| ≤
      (Real.sqrt (6 ^ d) + Real.sqrt (12 ^ d)) *
        ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ t * chainOsc z mΞ φ t x := by
  set b : ℤ → ℝ := fun t ↦ (3 : ℝ) ^ t * chainOsc z mΞ φ t x with hb
  have hb0 : ∀ t, 0 ≤ b t := fun t ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _)
  set m : ℤ → ℝ := fun t ↦ volumeAverage (cube x t ∩ cube z mΞ) φ with hm
  have hfin : ∀ (w : Vec d) (t : ℤ), volume (cube w t ∩ cube z mΞ) ≠ ⊤ := fun w t ↦
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hmem : ∀ (w : Vec d) (t : ℤ), MemLp φ 2 (volume.restrict (cube w t ∩ cube z mΞ)) :=
    fun w t ↦ hφ.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hpos : ∀ t : ℤ, 0 < (volume (cube x t ∩ cube z mΞ)).toReal := fun t ↦
    (isBox_cube_inter hx t).volume_toReal_pos
  -- one step of the chain of boxes
  have hstep : ∀ t : ℤ, |m t - m (t + 1)| ≤ Real.sqrt (6 ^ d) * b (t + 1) := fun t ↦ by
    obtain ⟨hsub, hvol⟩ := chain_step_subset hx t
    exact (chain_abs_average_sub_le (hfin x t) (hpos t) (hmem x t) _).trans
      (chain_normalized_sub_le hsub (hpos t) hvol hφ)
  have htel : ∀ n : ℤ, i + 1 ≤ n →
      |m (i + 1) - m n| ≤ Real.sqrt (6 ^ d) * ∑ t ∈ Finset.Ioc (i + 1) n, b t := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
        rw [chain_sum_Ioc_succ b hn, mul_add]
        exact (abs_sub_le _ (m n) _).trans (add_le_add ih (hstep n))
  have hlast : |m (k + 2) - volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ| ≤
      Real.sqrt (12 ^ d) * b (k + 2) := by
    obtain ⟨hsub, hA, hvol⟩ := chain_cell_subset hmeet hxy
    rw [abs_sub_comm]
    exact (chain_abs_average_sub_le (hfin _ _) hA (hmem _ _) _).trans
      (chain_normalized_sub_le hsub hA hvol hφ)
  have hsingle : b (k + 2) ≤ ∑ t ∈ Finset.Ioc (i + 1) (k + 2), b t :=
    Finset.single_le_sum (fun t _ ↦ hb0 t) (Finset.mem_Ioc.2 ⟨by lia, le_rfl⟩)
  rw [add_mul]
  exact (abs_sub_le _ (m (k + 2)) _).trans (add_le_add (htel _ (by lia))
    (hlast.trans (mul_le_mul_of_nonneg_left hsingle (Real.sqrt_nonneg _))))

/-! ### Measurability and the averaged oscillation -/

private theorem chain_measurable_setIntegral (z : Vec d) (mΞ l : ℤ) {F : Vec d → Vec d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun x ↦ ∫ w in cube x l ∩ cube z mΞ, F x w := by
  have e : (fun x ↦ ∫ w in cube x l ∩ cube z mΞ, F x w) = fun x ↦ ∫ w in cube z mΞ,
      {p : Vec d × Vec d | p.2 ∈ cube p.1 l}.indicator (Function.uncurry F) (x, w) := by
    funext x
    rw [Set.inter_comm, ← setIntegral_indicator (isBox_cube x l).measurableSet]
    rfl
  rw [e]
  exact (StronglyMeasurable.integral_prod_right'
    (hF.indicator (chain_measurableSet_cube_pair l)).stronglyMeasurable).measurable

theorem chain_measurable_volumeAverage (z : Vec d) (mΞ l : ℤ) {F : Vec d → Vec d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun x ↦ volumeAverage (cube x l ∩ cube z mΞ) (F x) := by
  have hvol : Measurable fun x ↦ (volume (cube x l ∩ cube z mΞ)).toReal := by
    have e : (fun x ↦ (volume (cube x l ∩ cube z mΞ)).toReal) =
        fun x ↦ ∫ _ in cube x l ∩ cube z mΞ, (1 : ℝ) := by
      funext x
      rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_one]
    rw [e]
    exact chain_measurable_setIntegral z mΞ l (F := fun _ _ ↦ 1) measurable_const
  exact hvol.inv.mul (chain_measurable_setIntegral z mΞ l hF)

theorem chain_measurable_osc (z : Vec d) (mΞ l : ℤ) (hφ : Measurable φ) :
    Measurable (chainOsc z mΞ φ l) := by
  have hm : Measurable fun x ↦ volumeAverage (cube x l ∩ cube z mΞ) φ :=
    chain_measurable_volumeAverage z mΞ l (F := fun _ ↦ φ) (hφ.comp measurable_snd)
  have h : Measurable fun x ↦ volumeAverage (cube x l ∩ cube z mΞ)
      fun w ↦ (φ w - volumeAverage (cube x l ∩ cube z mΞ) φ) ^ 2 :=
    chain_measurable_volumeAverage z mΞ l
      (((hφ.comp measurable_snd).sub (hm.comp measurable_fst)).pow_const 2)
  exact measurable_const.mul h.sqrt

/-- `M_l` is bounded on `Ξ`. -/
private theorem chain_exists_osc_bound (z : Vec d) (mΞ l : ℤ)
    (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) :
    ∃ C : ℝ, ∀ x ∈ cube z mΞ, chainOsc z mΞ φ l x ≤ C := by
  set c : ℝ := min ((3 : ℝ) ^ l / 2) ((3 : ℝ) ^ mΞ) with hc
  have hc0 : 0 < c := lt_min (by positivity) (zpow_pos three_pos _)
  refine ⟨(3 : ℝ) ^ (-min l mΞ) * Real.sqrt ((c ^ d)⁻¹ * ∫ w in cube z mΞ, φ w ^ 2),
    fun x hx ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zpow_nonneg zero_le_three _)⟩
  set B := cube x l ∩ cube z mΞ with hB
  have hBfin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hlow : c ^ d ≤ (volume B).toReal := chain_volume_cube_inter_ge hx l
  have hφB : MemLp φ 2 (volume.restrict B) :=
    hφ.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hBpos : 0 < (volume B).toReal := (pow_pos hc0 d).trans_le hlow
  have h := chain_sq_split hBfin hBpos hφB 0
  simp only [sub_zero] at h
  refine le_trans (le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) h.symm) ?_
  exact mul_le_mul (inv_anti₀ (pow_pos hc0 d) hlow)
    (setIntegral_mono_set hφ.integrable_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ Set.inter_subset_right h))
    (integral_nonneg fun _ ↦ sq_nonneg _) (inv_nonneg.2 (pow_nonneg hc0.le d))

/-- `M_l²` is integrable on `V ⊆ Ξ`, so `M̄_l(φ; V)²` is its average. -/
theorem chain_integrable_osc_sq {V : Set (Vec d)} (hV : MeasurableSet V) (hVΞ : V ⊆ cube z mΞ)
    (l : ℤ) (hφm : Measurable φ) (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) :
    Integrable (fun x ↦ chainOsc z mΞ φ l x ^ 2) (volume.restrict V) := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono hVΞ))
  obtain ⟨C, hC⟩ := chain_exists_osc_bound z mΞ l hφ
  refine Integrable.of_bound ((chain_measurable_osc z mΞ l hφm).pow_const 2).aestronglyMeasurable
    (C ^ 2) ((ae_restrict_mem hV).mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (chainOsc_nonneg _ _ _ _ _) (hC x (hVΞ hx)) 2

theorem chain_averagedOscillation_sq (z : Vec d) (mΞ l : ℤ) (φ : Vec d → ℝ) (V : Set (Vec d)) :
    averagedOscillation z mΞ l φ V ^ 2 = volumeAverage V fun x ↦ chainOsc z mΞ φ l x ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ sq_nonneg _))

/-- `M_l`, hence `M̄_l`, depends on `φ` only up to a null set of `Ξ`. -/
theorem chain_osc_congr {ψ : Vec d → ℝ} (h : φ =ᵐ[volume.restrict (cube z mΞ)] ψ) :
    chainOsc z mΞ φ = chainOsc z mΞ ψ := by
  funext l x
  have h' : φ =ᵐ[volume.restrict (cube x l ∩ cube z mΞ)] ψ :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h
  have hm : volumeAverage (cube x l ∩ cube z mΞ) φ = volumeAverage (cube x l ∩ cube z mΞ) ψ := by
    rw [volumeAverage, volumeAverage, integral_congr_ae h']
  have hs : volumeAverage (cube x l ∩ cube z mΞ)
        (fun w ↦ (φ w - volumeAverage (cube x l ∩ cube z mΞ) ψ) ^ 2) =
      volumeAverage (cube x l ∩ cube z mΞ)
        fun w ↦ (ψ w - volumeAverage (cube x l ∩ cube z mΞ) ψ) ^ 2 :=
    congrArg ((volume (cube x l ∩ cube z mΞ)).toReal⁻¹ * ·)
      (integral_congr_ae (h'.mono fun w hw ↦ by simp only [hw]))
  simp only [chainOsc, cubeOscillation, normalizedL2On, hm, hs]

end AnomalousScaling.TwoLevel
