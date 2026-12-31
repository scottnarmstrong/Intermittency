module

public import AnomalousScaling.Block.Defect3.ForcingBand
public import Homogenization.Sobolev.L2Ambient
import AnomalousScaling.Block.Defect3.JointL2
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Geometry
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainB.Gagliardo
import AnomalousScaling.FirstOrder.Shell.Small
import Mathlib.MeasureTheory.Integral.Prod
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# Measurability of the actual forcing observables

The partition forcing is unchanged almost everywhere when its scalar
input is replaced by a jointly measurable L² representative.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder DivergenceFormProcess.Decay
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

private theorem blk_measurable_partition_shell {d : ℕ} (k : ℤ) (y : Fin d → ℤ) :
    Measurable fun p : Vec d × ShellField d ↦ partitionShell p.2 k y p.1 := by
  refine measurable_uncurry_of_continuous_of_measurable
    (fun j ↦ (chain_contDiff_partitionShell j k y).continuous) (fun x ↦ ?_)
  refine measurable_pi_iff.2 fun i ↦ ?_
  have hd (b : Fin d) : Measurable fun j : ShellField d ↦
      euclideanCoordDeriv b (fun z ↦ j z b i) x := by
    let L : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ b i)
    have h (j : ShellField d) : euclideanCoordDeriv b (fun z ↦ j z b i) x =
        ShellField.deriv j x (basisVec b) b i := by
      have hd' := L.hasFDerivAt.comp x (ShellField.hasFDerivAt j x)
      exact congrArg (fun D : Vec d →L[ℝ] ℝ ↦ D (basisVec b)) hd'.fderiv
    simp_rw [h]
    exact (L.continuous.comp (((ContinuousLinearMap.apply ℝ (Mat d) (basisVec b)).continuous).comp
      (ShellField.continuous_eval_deriv x))).measurable
  have hs : Measurable fun j : ShellField d ↦ skewFieldDiv (fun z ↦ j z) x i := by
    simp only [skewFieldDiv_apply]
    exact Finset.measurable_fun_sum _ fun b _ ↦ hd b
  simp only [partitionShell, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (hs.const_mul _).sub ?_
  change Measurable (fun j : ShellField d ↦
    ∑ a, j x i a * euclideanGradient (partitionBump k y) x a)
  exact Finset.measurable_fun_sum _ fun a _ ↦ (ShellField.measurable_eval_entry x i a).mul_const _

private theorem blk_measurable_partitionTerm {d : ℕ} (x : Vec d) (m k : ℤ)
    (j : Fin d → ℤ) {F : (ℤ → ShellField d) × Vec d → ℝ} (hF : Measurable F) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      (F p - volumeAverage (cube (latticePt k j) (k + 1) ∩ cube x m) (fun z ↦ F (p.1, z))) •
        partitionShell (p.1 k) k j p.2) := by
  let Ω := ℤ → ShellField d
  let T (p : Ω × Vec d) : Vec d × ShellField d := (p.2, p.1 k)
  have hk : Measurable (fun ω : Ω ↦ ω k) := measurable_pi_apply k
  have hp : Measurable T := measurable_snd.prodMk (hk.comp measurable_fst)
  let J (p : Vec d × ShellField d) := partitionShell p.2 k j p.1
  have hJ : Measurable J := blk_measurable_partition_shell (d := d) k j
  have hs : Measurable (J ∘ T) := hJ.comp hp
  let A := cube (latticePt k j) (k + 1) ∩ cube x m
  have hm : Measurable (fun ω : Ω ↦ volumeAverage A (fun z ↦ F (ω, z))) := by
    unfold volumeAverage
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable.const_mul _
  refine measurable_pi_iff.2 fun b ↦ ?_
  change Measurable (fun p : Ω × Vec d ↦
    (F p - volumeAverage A (fun z ↦ F (p.1, z))) * (J ∘ T) p b)
  exact (hF.sub (hm.comp measurable_fst)).mul ((measurable_pi_apply b).comp hs)

private theorem blk_joint_partition_band {d : ℕ} (x : Vec d) (L m : ℤ)
    {f : (ℤ → ShellField d) → Vec d → ℝ} {w : (ℤ → ShellField d) → ScalarL2 (cube x m)}
    (hw : StronglyMeasurable w) (hf : ∀ ω, f ω =ᵐ[volume.restrict (cube x m)] w ω) :
    ∃ G : (ℤ → ShellField d) × Vec d → Vec d, Measurable G ∧ ∀ ω,
      partitionForcingBand ω L m x m (f ω) =ᵐ[volume.restrict (cube x m)] fun z ↦ G (ω, z) := by
  let V := cube x m
  let Ω := ℤ → ShellField d
  let I := Finset.Ioc L m
  obtain ⟨F, hF, hFw⟩ := blk_exists_joint_l2_representative hw
  have hFf (ω : Ω) : f ω =ᵐ[volume.restrict V] fun z ↦ F (ω, z) :=
    (hf ω).trans (hFw ω).symm
  choose Y hY using (fun k : ℤ ↦ chain_exists_index k (isBox_cube x m).isBounded)
  let A (k : ℤ) (j : Fin d → ℤ) := cube (latticePt k j) (k + 1) ∩ V
  let G (p : Ω × Vec d) := ∑ k ∈ I, ∑ j ∈ Y k,
    (F p - volumeAverage (A k j) (fun z ↦ F (p.1, z))) • partitionShell (p.1 k) k j p.2
  refine ⟨G, ?_, ?_⟩
  · exact Finset.measurable_fun_sum I fun k _ ↦ Finset.measurable_fun_sum (Y k) fun j _ ↦
      blk_measurable_partitionTerm x m k j hF
  · intro ω
    have hc : ∀ᵐ z ∂volume.restrict V, ∀ k : ℤ,
        partitionForcing (ω k) k x m (f ω) z =
          partitionForcing (ω k) k x m (fun p ↦ F (ω, p)) z :=
      ae_all_iff.2 fun k ↦ chain_forcing_congr (ω k) k (hFf ω)
    filter_upwards [hc, ae_restrict_mem ((isBox_cube x m).measurableSet)] with z hz hzV
    unfold partitionForcingBand G
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hz k, partitionForcing]
    exact chain_tsum_eq_sum (ω k) (fun j ↦ (hY k j).2) hzV _

private theorem blk_measurable_fractional_kernel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (s : ℝ) {G : Ω × Vec d → Vec d} (hG : Measurable G) :
    Measurable fun p : (Ω × Vec d) × Vec d ↦
      ENNReal.ofReal (vecNormSq (G p.1 - G (p.1.1, p.2))) *
        ENNReal.ofReal (vecNorm (p.1.2 - p.2)) ^ (-((d : ℝ) + 2 * s)) := by
  refine ((chain_continuous_vecNormSq.measurable.comp
    ((hG.comp measurable_fst).sub (hG.comp (measurable_fst.fst.prodMk measurable_snd)))).ennreal_ofReal).mul ?_
  have hc : Continuous (vecNorm : Vec d → ℝ) := (PiLp.continuous_toLp 2 _).norm
  exact ((hc.measurable.comp (measurable_fst.snd.sub measurable_snd)).ennreal_ofReal).pow_const _

/-- Both norms of the partition forcing are measurable on every subcube
when the scalar input is a measurable L² family on the outer cube. -/
theorem blk_measurable_partition_forcing_norms {d : ℕ} (s : ℝ) (x : Vec d) (L m : ℤ)
    {W : Set (Vec d)} (hW : W ⊆ cube x m)
    {f : (ℤ → ShellField d) → Vec d → ℝ} {w : (ℤ → ShellField d) → ScalarL2 (cube x m)}
    (hw : StronglyMeasurable w) (hf : ∀ ω, f ω =ᵐ[volume.restrict (cube x m)] w ω) :
    Measurable (fun ω : ℤ → ShellField d ↦
      normalizedL2On W (fun z ↦ vecNorm (partitionForcingBand ω L m x m (f ω) z))) ∧
    Measurable (fun ω : ℤ → ShellField d ↦ fracSeminorm s W (partitionForcingBand ω L m x m (f ω))) := by
  obtain ⟨G, hG, hGf⟩ := blk_joint_partition_band x L m hw hf
  have hh (ω) := ae_restrict_of_ae_restrict_of_subset hW (hGf ω)
  constructor
  · have he (ω : ℤ → ShellField d) :
        normalizedL2On W (fun z ↦ vecNorm (partitionForcingBand ω L m x m (f ω) z)) =
          normalizedL2On W (fun z ↦ vecNorm (G (ω, z))) :=
      Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae
        ((hh ω).mono fun _ h ↦ congrArg vecNorm h)
    simp_rw [he, normalizedL2On, volumeAverage, vecNorm_sq_eq_vecNormSq]
    exact (((chain_continuous_vecNormSq.measurable.comp hG).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict W)).measurable.const_mul _).sqrt
  · have he (ω : ℤ → ShellField d) : fracSeminorm s W (partitionForcingBand ω L m x m (f ω)) =
        fracSeminorm s W (fun z ↦ G (ω, z)) := foShell_fracSeminorm_congr s (hh ω)
    simp_rw [he, fracSeminorm]
    exact (((blk_measurable_fractional_kernel s hG).lintegral_prod_right'
      (ν := volume.restrict W)).lintegral_prod_right'
        (ν := volume.restrict W)).const_mul _ |>.pow_const _

end AnomalousScaling.Block
