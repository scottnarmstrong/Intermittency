module

public import SpontaneousStochasticity.Interfaces.Energygood
public import SpontaneousStochasticity.Radial.PhysicalComparison
import Mathlib.Analysis.Matrix.Normed
import Homogenization.Sobolev.PotentialSolenoidalCubeBridge

/-! # The fractional load on a physical centered cube -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory FractionalNecas Radial ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Support Algsuperdiff.Section3.Provider.Corrector
open Interfaces
open scoped ENNReal Matrix.Norms.Elementwise

private theorem energy_column_divergence_continuous {d : ℕ} {B : Vec d → Mat d}
    (hB : ContDiff ℝ 1 B) : Continuous (Blocksetup.blockColumnDivergence B) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  exact ((contDiff_pi.mp (contDiff_pi.mp hB i) j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

private theorem energy_open_origin_eq {d : ℕ} (k : ℤ) :
    openCube (0 : Vec d) ((3 : ℝ) ^ k) = openCubeSet (originCube d k) := by
  rw [openCube_eq_translateSet_originCube, translateSet_zero]

private theorem energy_fractional_kernel_ae {d : ℕ} (s : FractionalOrder)
    {g : Vec d → Vec d} (μ : Measure (Vec d)) [SFinite μ]
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (cubeEuclideanWspKernel s FiniteLpExponent.two g) (μ.prod μ) := by
  have hd : Continuous (fun z : Vec d × Vec d => euclideanDist z.1 z.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.ofVecL d).continuous.comp continuous_fst).sub
      ((HilbertVec.ofVecL d).continuous.comp continuous_snd)).norm
  have h₁ := hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
  have h₂ := hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
  exact (hd.measurable.pow_const _).aestronglyMeasurable.smul
    ((HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable (h₁.sub h₂))

/-- The good-event seminorm bound supplies both forms of fractional
membership and the L² data for Dirichlet replacement. -/
theorem block_local_load_memLp {d : ℕ} (k : ℤ)
    (w : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ k))) {σ : ℝ}
    (hσ : 0 < σ) {B : Vec d → Mat d} (hB : ContDiff ℝ 1 B) (adjoint : Bool) {L : ℝ}
    (hsize : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
      Blocksetup.blockFractionalSeminorm 0 k (Energygood.blockLocalLoad σ k adjoint B w.toFun) ≤
        ENNReal.ofReal L) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
    let μ := necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ k)
    let g := Energygood.blockLocalLoad σ k adjoint B w.toFun
    MemVectorL2 Q g ∧ MemLp (fun x => HilbertVec.ofVec (g x)) 2 μ ∧
      MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
        (μ.prod (volume.restrict Q)) ∧
      Blocksetup.blockFractionalSeminorm 0 k g =
        eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
          (μ.prod (volume.restrict Q)) := by
  intro Q μ g
  let W := originCube d k
  let ρ := volume.restrict Q
  let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  let G := cubeEuclideanWspKernel s FiniteLpExponent.two g
  have hQ : IsOpenBoundedConvexDomain Q := by
    rw [show Q = openCubeSet W from energy_open_origin_eq k]
    exact isOpenBoundedConvexDomain_openCubeSet W
  let : IsFiniteMeasure ρ := hQ.isFiniteMeasure_restrict_volume
  have hBar : ContDiff ℝ 1 (fun x => Compare.comparisonOrient adjoint (B x)) := by
    cases adjoint with
    | false => exact hB
    | true =>
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      exact contDiff_pi.mp (contDiff_pi.mp hB j) i
  have hb := energy_column_divergence_continuous hBar
  obtain ⟨M, hM⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hb.continuousOn
  have hbtop : MemLp (Blocksetup.blockColumnDivergence (fun x => Compare.comparisonOrient adjoint (B x))) ∞ ρ :=
    MemLp.of_bound hb.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hQ.isOpen.measurableSet fun x hx => hM x (subset_closure hx))
  have hu : MemLp (fun x => σ * (w x - volumeAverage Q w.toFun)) 2 ρ :=
    (w.memL2.sub (memLp_const _)).const_mul _
  have hg : MemVectorL2 Q g := by
    exact hu.smul hbtop
  have hμ : μ = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d)⁻¹ • ρ :=
    necas_cube_measure_eq_restrict _ (by positivity)
  have hg₂ : MemLp (fun x => HilbertVec.ofVec (g x)) 2 μ := by
    rw [hμ]
    exact ((HilbertVec.ofVecL d).comp_memLp' hg).smul_measure ENNReal.ofReal_ne_top
  have hG : AEStronglyMeasurable G (μ.prod ρ) := by
    rw [hμ, Measure.prod_smul_left]
    exact (energy_fractional_kernel_ae s ρ hg.aestronglyMeasurable).smul_measure _
  have hNorm : Blocksetup.blockFractionalSeminorm 0 k g = eLpNorm G 2 (μ.prod ρ) := by
    change eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two (fun x => g (x + 0)))
      FiniteLpExponent.two.exponent _ = _
    rw [← radial_translate_gagliardo_kernel, FiniteLpExponent.two_exponent,
      eLpNorm_comp_measurePreserving hG (radial_translate_gagliardo_measure 0 k)]
  refine ⟨hg, hg₂, memLp_iff.mpr ?_, hNorm⟩
  change eLpNorm G 2 (μ.prod ρ) < ⊤
  rw [← hNorm]
  by_contra! h
  have htop : Blocksetup.blockFractionalSeminorm 0 k g = ⊤ := top_le_iff.mp h
  change _ * Blocksetup.blockFractionalSeminorm 0 k g ≤ _ at hsize
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hsize
  exact ENNReal.ofReal_lt_top.not_ge hsize

end SpontaneousStochasticity.Energy
