module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.FirstOrder.OneShell12.CentredTerms
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.ChainB.Cells
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of the negative size of one shell's forcing

`𝗊(U;𝔊_K(φ))` of AZ `(e.fo.centred)` (`sections/13-first-order.tex:296`) is a random variable, so
that its conditional `L¹⁶` norm has its usual meaning.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The partition forcing depends on `φ` only up to a null set of `V`. -/
theorem oneShell_forcing_congr (j : ShellField d) (k : ℤ) (xV : Vec d) (mV : ℤ)
    {φ ψ : Vec d → ℝ} (h : φ =ᵐ[volume.restrict (cube xV mV)] ψ) :
    partitionForcing j k xV mV φ =ᵐ[volume.restrict (cube xV mV)]
      partitionForcing j k xV mV ψ := by
  filter_upwards [h] with x hx
  refine tsum_congr fun w ↦ ?_
  have havg : volumeAverage (cube (latticePt k w) (k + 1) ∩ cube xV mV) φ =
      volumeAverage (cube (latticePt k w) (k + 1) ∩ cube xV mV) ψ := by
    unfold volumeAverage
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h)]
  rw [hx, havg]

/-- `ω ↦ 𝗊(y+□_t;𝔊_{K ω}(φ ω))` is measurable, for a cube of `V` and a family `φ` with a jointly
measurable version `Φ`. -/
theorem oneShell_measurable_negForcing [NeZero d] {Ω : Type*} {G mΩ : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {K : Ω → ShellField d} (hK : Measurable[mΩ] K) (σ : ℝ) (k : ℤ) {xV y : Vec d}
    {mV t : ℤ} (hU : cube y t ⊆ cube xV mV) (φ : Ω → H1Function (cube xV mV))
    {Φ : Ω × Vec d → ℝ} (hΦ : Measurable[G.prod inferInstance] Φ)
    (hae : ∀ ω, (fun x ↦ Φ (ω, x)) =ᵐ[volume.restrict (cube xV mV)] (φ ω).toFun) :
    Measurable[mΩ] fun ω ↦
      foNegForcing σ y t (partitionForcing (K ω) k xV mV (φ ω).toFun) := by
  have hΦL : ∀ ω, MemLp (fun x ↦ Φ (ω, x)) 2 (volume.restrict (cube xV mV)) := fun ω ↦
    (φ ω).memL2.ae_eq (hae ω).symm
  have hUm : MeasurableSet (cube y t) := (compare_cube_domain y t).1.isOpen.measurableSet
  set g : Ω → Vec d → Vec d := fun ω ↦ partitionForcing (K ω) k xV mV (φ ω).toFun with hg
  have hgL : ∀ ω, MemVectorL2 (cube y t) (g ω) := fun ω ↦
    chain_memVectorL2_forcing (K ω) k hUm hU (φ ω).memL2
  have hint : ∀ W, MeasurableSet W → W ⊆ cube y t → ∀ i,
      Measurable[mΩ] fun ω ↦ ∫ x in W, g ω x i := fun W hW hWU i ↦ by
    have h : (fun ω ↦ ∫ x in W, g ω x i) =
        fun ω ↦ ∫ x in W, partitionForcing (K ω) k xV mV (fun p ↦ Φ (ω, p)) x i := by
      funext ω
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hWU.trans hU)
        (oneShell_forcing_congr (K ω) k xV mV (hae ω).symm)] with x hx
      exact congrFun hx i
    rw [h]
    exact (oneShell_stronglyMeasurable_forcing_integral hG hK k i hW (hWU.trans hU) hΦ
      hΦL).measurable
  have havg : ∀ W, MeasurableSet W → W ⊆ cube y t → ∀ i, Measurable[mΩ] fun ω ↦
      volumeAverage W fun x ↦ g ω x i - volumeAverage (cube y t) fun p ↦ g ω p i :=
    fun W hW hWU i ↦ by
      have hfin : volume W ≠ ∞ := ne_top_of_le_ne_top (compare_cube_domain y t).2.2.1
        (measure_mono hWU)
      have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hfin
      have h : (fun ω ↦ volumeAverage W fun x ↦
            g ω x i - volumeAverage (cube y t) fun p ↦ g ω p i) =
          fun ω ↦ (volume W).toReal⁻¹ * ((∫ x in W, g ω x i) -
            (volume W).toReal * ((volume (cube y t)).toReal⁻¹ * ∫ p in cube y t, g ω p i)) := by
        funext ω
        have hi : IntegrableOn (fun x ↦ g ω x i) W volume :=
          (MemLp.mono_measure (Measure.restrict_mono hWU le_rfl)
            (memLp_pi_iff.1 (hgL ω) i)).integrable one_le_two
        unfold volumeAverage
        rw [integral_sub hi (integrable_const _), setIntegral_const, smul_eq_mul, measureReal_def]
      rw [h]
      exact ((hint W hW hWU i).sub
        (((hint _ hUm subset_rfl i).const_mul _).const_mul _)).const_mul _
  unfold foNegForcing besovNegSeminorm
  refine ((Measurable.ennreal_toReal ((Measurable.tsum fun n ↦ ?_).pow_const
    _)).const_mul _).const_mul _
  have hle : t - (n : ℤ) ≤ t := by lia
  have hfin := finite_cellIndex_of_le (d := d) hle
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine ((Finset.measurable_fun_sum _ fun z hz ↦ ?_).div_const _).const_mul _
  have hsub := rotCube_subcube_subset (1 : Mat d) y (l := t) (n := n) (z := z)
    (hfin.mem_toFinset.1 hz)
  simp only [compare_rotCube_one] at hsub ⊢
  refine Measurable.ennreal_ofReal ?_
  unfold vecNormSq vecDot
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  have h := havg _ (compare_cube_domain _ _).1.isOpen.measurableSet hsub i
  exact h.mul h

end AnomalousScaling.FirstOrder
