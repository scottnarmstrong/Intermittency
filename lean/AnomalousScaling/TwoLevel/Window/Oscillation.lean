module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Frozen.cube_isDomain

/-!
# The integrand of the averaged oscillation

AZ `sections/09-two-levels.tex:107-111`: for a cube `Ξ` and `φ ∈ L²(Ξ)`, the map
`x ↦ M((x + □_l) ∩ Ξ; φ)²` is measurable and bounded on `Ξ`, hence integrable on every `V ⊆ Ξ`.
So `M̄_l(φ; V)` is the average written in the source.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem measurable_volumeAverage_cube_inter (l : ℤ) {Ξ : Set (Vec d)}
    (hΞ : MeasurableSet Ξ) {g : Vec d × Vec d → ℝ} (hg : StronglyMeasurable g) :
    Measurable fun x ↦ volumeAverage (cube x l ∩ Ξ) fun y ↦ g (x, y) := by
  set S : Set (Vec d × Vec d) := {p | p.2 ∈ cube p.1 l ∩ Ξ} with hS
  have hSm : MeasurableSet S := by
    have h : S = (fun p : Vec d × Vec d ↦ -p.1 + p.2) ⁻¹' openCubeSet (originCube d l) ∩
        Prod.snd ⁻¹' Ξ := by
      ext p
      simp only [hS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, cube,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [h]
    exact ((measurable_fst.neg.add measurable_snd)
      (isOpen_openCubeSet _).measurableSet).inter (measurable_snd hΞ)
  have hsec : ∀ x, MeasurableSet (cube x l ∩ Ξ) := fun x ↦
    (cube_isDomain x l).1.measurableSet.inter hΞ
  have hvol : Measurable fun x ↦ volume (cube x l ∩ Ξ) := measurable_measure_prodMk_left hSm
  have hint : StronglyMeasurable fun x ↦ ∫ y in cube x l ∩ Ξ, g (x, y) := by
    have h : (fun x ↦ ∫ y in cube x l ∩ Ξ, g (x, y)) =
        fun x ↦ ∫ y, S.indicator g (x, y) := by
      funext x
      rw [← integral_indicator (hsec x)]
      rfl
    rw [h]
    exact (hg.indicator hSm).integral_prod_right'
  exact hvol.ennreal_toReal.inv.mul hint.measurable

/-- `x ↦ M((x + □_l) ∩ Ξ; φ)` is measurable. -/
theorem measurable_cubeOscillation_cube_inter (z : Vec d) (mΞ l j : ℤ) {φ : Vec d → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (cube z mΞ))) :
    Measurable fun x ↦ cubeOscillation (cube x l ∩ cube z mΞ) j φ := by
  set ψ := hφ.mk φ with hψ
  have hψm : StronglyMeasurable ψ := hφ.stronglyMeasurable_mk
  have hcongr : ∀ x, cubeOscillation (cube x l ∩ cube z mΞ) j φ =
      cubeOscillation (cube x l ∩ cube z mΞ) j ψ := by
    intro x
    have h : φ =ᵐ[volume.restrict (cube x l ∩ cube z mΞ)] ψ :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hφ.ae_eq_mk
    have havg : volumeAverage (cube x l ∩ cube z mΞ) φ =
        volumeAverage (cube x l ∩ cube z mΞ) ψ := by
      rw [volumeAverage, volumeAverage, integral_congr_ae h]
    rw [cubeOscillation, cubeOscillation, normalizedL2On, normalizedL2On, havg]
    unfold volumeAverage
    refine congrArg (fun t ↦ _ * Real.sqrt (_ * t)) (integral_congr_ae ?_)
    filter_upwards [h] with y hy
    rw [hy]
  have hΞ := (cube_isDomain z mΞ).1.measurableSet
  have havg : Measurable fun x ↦ volumeAverage (cube x l ∩ cube z mΞ) ψ :=
    measurable_volumeAverage_cube_inter l hΞ (hψm.comp_measurable measurable_snd)
  have hsq : Measurable fun x ↦ volumeAverage (cube x l ∩ cube z mΞ) fun y ↦
      (ψ y - volumeAverage (cube x l ∩ cube z mΞ) ψ) ^ 2 :=
    measurable_volumeAverage_cube_inter (g := fun p ↦
        (ψ p.2 - volumeAverage (cube p.1 l ∩ cube z mΞ) ψ) ^ 2) l hΞ
      (((hψm.comp_measurable measurable_snd).sub
        (havg.comp measurable_fst).stronglyMeasurable).pow 2)
  simp only [hcongr]
  exact hsq.sqrt.const_mul _

private theorem IsBox.pow_le_volume_toReal {U : Set (Vec d)} {i : ℤ} (hU : IsBox U i) :
    ((3 : ℝ) ^ i / 4) ^ d ≤ (volume U).toReal := by
  obtain ⟨a, b, rfl, h⟩ := hU
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  rw [Real.volume_pi_Ioo_toReal fun k ↦ by linarith only [h3, (h k).1]]
  calc ((3 : ℝ) ^ i / 4) ^ d = ∏ _k : Fin d, (3 : ℝ) ^ i / 4 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ k, (b k - a k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (div_pos h3 four_pos).le) fun k _ ↦ (h k).1

/-- **Integrability of the integrand of `M̄_l`**: for `φ ∈ L²(Ξ)` and `V ⊆ Ξ`, the function
`x ↦ M((x + □_l) ∩ Ξ; φ)²` is integrable on `V`. -/
theorem integrableOn_sq_cubeOscillation_cube_inter (z : Vec d) (mΞ l : ℤ) {φ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (cube z mΞ))) {V : Set (Vec d)} (hV : V ⊆ cube z mΞ) :
    IntegrableOn (fun x ↦ cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ ^ 2) V := by
  set j := min l mΞ with hj
  set C : ℝ := (3 : ℝ) ^ (mΞ - j) *
    Real.sqrt ((volume (cube z mΞ)).toReal / ((3 : ℝ) ^ j / 4) ^ d) *
      cubeOscillation (cube z mΞ) mΞ φ with hC
  have hnonneg : ∀ (U : Set (Vec d)) (k : ℤ), 0 ≤ cubeOscillation U k φ := fun U k ↦
    mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hbound : ∀ x ∈ cube z mΞ, cubeOscillation (cube x l ∩ cube z mΞ) j φ ≤ C := by
    intro x hx
    have hQ := isBox_cube_inter hx l
    refine (cubeOscillation_le_of_subset_box (isBox_cube z mΞ) hQ Set.inter_subset_right
      hφ).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (zpow_nonneg (by norm_num) _)) (hnonneg _ _)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
      (pow_pos (div_pos (zpow_pos three_pos _) four_pos) _) hQ.pow_le_volume_toReal)
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2
    ((measure_mono hV).trans_lt (cube_isDomain z mΞ).2.1.measure_lt_top).ne
  refine Integrable.of_bound ((measurable_cubeOscillation_cube_inter z mΞ l j
    hφ.aestronglyMeasurable).pow_const 2).aestronglyMeasurable (C ^ 2) ?_
  refine ae_restrict_of_ae_restrict_of_subset hV
    (ae_restrict_of_forall_mem (cube_isDomain z mΞ).1.measurableSet fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hnonneg _ _) (hbound x hx) 2

end AnomalousScaling.TwoLevel
