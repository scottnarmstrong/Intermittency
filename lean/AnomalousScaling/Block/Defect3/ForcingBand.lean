module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.FractionalBound
import AnomalousScaling.TwoLevel.ChainB.L2Bound
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Summing the partition forcing over fresh shells

The fractional seminorm is an extended (L^2) seminorm of the increment
on the product cube. Its triangle inequality permits summation over the
fresh forcing band without a block-width loss.
-/

public section

open MeasureTheory Measure Homogenization Homogenization.Book.Ch02
open AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise

namespace AnomalousScaling.Block

private theorem blk_fracSeminorm_sum_le {ι : Type*} {d : ℕ} (W : Set (Vec d)) (s : ℝ)
    (I : Finset ι) (G : ι → Vec d → Vec d)
    (hG : ∀ j ∈ I, AEMeasurable (G j) (volume.restrict W)) :
    fracSeminorm s W (∑ j ∈ I, G j) ≤ ∑ j ∈ I, fracSeminorm s W (G j) := by
  let μ : Measure (Vec d) := volume.restrict W
  let ρ (p : Vec d × Vec d) := ENNReal.ofReal (vecNorm (p.1 - p.2)) ^ (-((d : ℝ) + 2 * s))
  have hρ : Measurable ρ := by
    refine (ENNReal.measurable_ofReal.comp ?_).pow_const _
    exact (((PiLp.continuous_toLp 2 _).comp (continuous_fst.sub continuous_snd)).norm).measurable
  let ν := (μ.prod μ).withDensity ρ
  let D : (Vec d → Vec d) →+ (Vec d × Vec d → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun g p ↦ WithLp.toLp 2 (g p.1 - g p.2)
      map_zero' := by (ext; simp)
      map_add' := fun g h ↦ by
        funext p
        simp only [WithLp.toLp_sub, Pi.add_apply, WithLp.toLp_add]
        abel }
  have hnorm (g : Vec d → Vec d) (hg : AEMeasurable g μ) :
      fracSeminorm s W g = ((volume W)⁻¹) ^ (1 / 2 : ℝ) * eLpNorm (D g) 2 ν := by
    have hD : AEMeasurable (D g) (μ.prod μ) :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        ((hg.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).sub
          (hg.comp_quasiMeasurePreserving quasiMeasurePreserving_snd))
    have hDν : AEStronglyMeasurable (D g) ν :=
      (hD.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hDν,
      ENNReal.toReal_ofNat, lintegral_withDensity_eq_lintegral_mul₀ hρ.aemeasurable
        (hD.enorm.pow_const 2), lintegral_prod _ (hρ.aemeasurable.mul (hD.enorm.pow_const 2)),
      fracSeminorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    congr 1
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (vecNormSq (g x - g y)) * ρ (x, y) =
      ρ (x, y) * ‖WithLp.toLp 2 (g x - g y)‖ₑ ^ (2 : ℝ)
    rw [mul_comm (ENNReal.ofReal _), ← ofReal_norm, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    change _ = ρ (x, y) * ENNReal.ofReal (vecNorm (g x - g y) ^ 2)
    rw [vecNorm_sq_eq_vecNormSq]
  have hsum : AEMeasurable (∑ j ∈ I, G j) μ :=
    Finset.aemeasurable_sum (μ := μ) I hG
  rw [hnorm _ hsum, _root_.map_sum]
  have hrw : (∑ j ∈ I, fracSeminorm s W (G j)) =
      ((volume W)⁻¹) ^ (1 / 2 : ℝ) * ∑ j ∈ I, eLpNorm (D (G j)) 2 ν := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hnorm _ (hG j hj)
  rw [hrw]
  exact mul_le_mul' le_rfl (eLpNorm_sum_le (by norm_num))

private theorem blk_forcing_L2_sum_le {ι : Type*} {d : ℕ} {W : Set (Vec d)}
    (hW0 : 0 < (volume W).toReal) (hWfin : volume W ≠ ∞)
    (I : Finset ι) (G : ι → Vec d → Vec d) (hG : ∀ j ∈ I, MemVectorL2 W (G j)) :
    normalizedL2On W (fun z ↦ vecNorm ((∑ j ∈ I, G j) z)) ≤
      ∑ j ∈ I, normalizedL2On W (fun z ↦ vecNorm (G j z)) := by
  let ν := normalizedVolumeMeasureOn W
  have hv : 0 < volume W := (ENNReal.toReal_pos_iff.1 hW0).1
  let T := Schauder.toEuc (d := d)
  have he {F : Vec d → Vec d} (hF : MemVectorL2 W F) : MemLp (fun z ↦ T (F z)) 2 (volume.restrict W) :=
    T.toContinuousLinearMap.comp_memLp' hF
  have hn {F : Vec d → Vec d} (hF : MemVectorL2 W F) :
      normalizedL2On W (fun z ↦ vecNorm (F z)) =
        (eLpNorm (fun z ↦ (WithLp.toLp 2 (F z) : EuclideanSpace ℝ (Fin d))) 2 ν).toReal := by
    have hh : MemLp (fun z ↦ vecNorm (F z)) 2 (volume.restrict W) := (he hF).norm
    rw [normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hv hWfin hh]
    exact congrArg ENNReal.toReal (eLpNorm_norm
      (hf := (he hF).aestronglyMeasurable.smul_measure _))
  have hsum : MemVectorL2 W (∑ j ∈ I, G j) := memLp_finsetSum' I hG
  rw [hn hsum]
  have hterm (j) (hj : j ∈ I) :
      eLpNorm (fun z ↦ (WithLp.toLp 2 (G j z) : EuclideanSpace ℝ (Fin d))) 2 ν ≠ ∞ := by
    exact ((he (hG j hj)).smul_measure (ENNReal.inv_ne_top.2 hv.ne')).eLpNorm_ne_top
  rw [Finset.sum_congr rfl fun j hj ↦ hn (hG j hj), ← ENNReal.toReal_sum hterm]
  apply ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hterm)
  rw [show (fun z ↦ (WithLp.toLp 2 ((∑ j ∈ I, G j) z) : EuclideanSpace ℝ (Fin d))) =
      ∑ j ∈ I, fun z ↦ (WithLp.toLp 2 (G j z) : EuclideanSpace ℝ (Fin d)) from
    funext fun z ↦ by rw [Finset.sum_apply, WithLp.toLp_sum, Finset.sum_apply]]
  exact eLpNorm_sum_le (by norm_num)

/-- The finite fresh-band (L^2) bound from the per-shell partition estimate. -/
theorem blk_exists_partition_forcing_band_L2_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℤ → ShellField d) (x y : Vec d) (L m i : ℤ),
      cube y i ⊆ cube x m → ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (cube x m)) →
      normalizedL2On (cube y i) (fun z ↦ vecNorm (partitionForcingBand ω L m x m f z)) ≤
        C * ∑ k ∈ Finset.Ioc L m, (Root.shellSize 0 k (foNbhd k (cube y i)) (ω k)).toReal *
          ∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k) *
            averagedOscillation x m l f (cube y i) := by
  obtain ⟨C, hC, h⟩ := two_chain_forcing_L2 d
  refine ⟨C, hC, ?_⟩
  intro ω x y L m i hsub f hf
  let I := Finset.Ioc L m
  let G := fun k ↦ partitionForcing (ω k) k x m f
  have hG (k) := h (ω k) k x m (cube y i) i (isBox_cube y i) hsub f hf
  have hv := isBox_cube y i
  have hsum : partitionForcingBand ω L m x m f = ∑ k ∈ I, G k :=
    funext fun z ↦ (Finset.sum_apply z I G).symm
  rw [hsum]
  refine (blk_forcing_L2_sum_le hv.volume_toReal_pos hv.isBounded.measure_lt_top.ne
    I G (fun k _ ↦ (hG k).1)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ (hG k).2.trans_eq (by unfold foNbhd; ring)

/-- The finite fresh-band fractional estimate from the per-shell partition
estimate. All quantities are written in extended form until the bounds
show finiteness. -/
theorem blk_exists_partition_forcing_band_frac_le (d : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℤ → ShellField d) (x y : Vec d) (L m i : ℤ),
      cube y i ⊆ cube x m → ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (cube x m)) →
      ENNReal.ofReal ((3 : ℝ) ^ (s * i)) * fracSeminorm s (cube y i)
          (partitionForcingBand ω L m x m u) ≤
        ENNReal.ofReal C * ∑ k ∈ Finset.Ioc L m, Root.shellSize 0 k (foNbhd k (cube y i)) (ω k) *
          ENNReal.ofReal ((3 : ℝ) ^ min (s * ((i : ℝ) - k)) ((i : ℝ) - k)) *
          (∑' n : ℕ, ENNReal.ofReal
              ((3 : ℝ) ^ (-(3 / 2) * max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
            ENNReal.ofReal (averagedOscillation x m (k + 2 - n) u (cube y i) ^ 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := two_chain_forcing_frac d hs
  refine ⟨C, hC, ?_⟩
  intro ω x y L m i hsub u hu
  let I := Finset.Ioc L m
  let G := fun k ↦ partitionForcing (ω k) k x m u
  have hG (k : ℤ) : MemVectorL2 (cube y i) (G k) :=
    chain_memVectorL2_forcing (ω k) k (isBox_cube y i).measurableSet hsub hu
  have hsum : partitionForcingBand ω L m x m u = ∑ k ∈ I, G k :=
    funext fun z ↦ (Finset.sum_apply z I G).symm
  rw [hsum]
  refine (mul_le_mul' le_rfl (blk_fracSeminorm_sum_le (cube y i) s I G
    (fun k _ ↦ (hG k).aestronglyMeasurable.aemeasurable))).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    (h (ω k) k x m (cube y i) i (isBox_cube y i) hsub u hu).trans_eq (by unfold foNbhd; ring)

end AnomalousScaling.Block
