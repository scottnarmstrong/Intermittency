module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Reinsert.FluxMoments
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Algsuperdiff.Section4.Support.NormalizedL2
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The square-integrable flux at fixed viscosity -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Grad MeasureTheory FractionalNecas Blocks
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- At fixed viscosity, the order-four block energy on a single centered cube
and the unit-cube supremum moment of the coefficient suffice for the
square-integrable flux in sections/05-contraction.tex:354. The spatial window
in Hölder's inequality is the common centered subcube. -/
theorem reinsertion_flux_memLp_of_block_energy {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ) {R : ℝ} (hR : 0 < R)
    (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (hD : MemLp (fun ω => Interfaces.Energy.blockNormalizedEnergy ν σ (openCube 0 R)
      (Interfaces.Energy.blockGradientRealization e F ω)) 4 P.toMeasure) :
    MemLp (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) 2 P.toMeasure := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let E (ω : ShellSequence d) := normalizedL2On (openCube 0 R) (fun x => ‖shellRealization G ω x‖)
  let c := Real.sqrt (ν / σ)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hν hσ)
  have hD' : MemLp (c • E) 4 P.toMeasure := by
    have hg (ω : ShellSequence d) (x : Vec d) :
        HilbertVec.ofVec (Interfaces.Energy.blockGradientRealization e F ω x) =
          shellRealization G ω x := by
      change HilbertVec.ofVec (e + (shellRealization (⇑F) ω x).toVec) =
        HilbertVec.ofVec e + shellRealization (⇑F) ω x
      rw [show ∀ a b : Vec d, HilbertVec.ofVec (a + b) =
        HilbertVec.ofVec a + HilbertVec.ofVec b from (HilbertVec.ofVecL d).map_add,
        HilbertVec.ofVec_toVec]
    change MemLp (fun ω => Real.sqrt (ν / σ) *
      normalizedL2On (openCube 0 R) (fun x => ‖shellRealization G ω x‖)) 4 P.toMeasure
    simpa only [Interfaces.Common.blockNormalizedEnergy, hg] using hD
  have hE : MemLp E 4 P.toMeasure := by
    have he := hD'.const_smul c⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at he
  let η := necasCubeMeasure (0 : Vec d) R
  let r := min R 1
  have hr : 0 < r := lt_min hR zero_lt_one
  let θ := necasCubeMeasure (0 : Vec d) r
  have hprob {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (necasCubeMeasure (0 : Vec d) s) := by
    refine ⟨?_⟩
    rw [necas_cube_measure_eq_restrict _ hs, Measure.smul_apply, Measure.restrict_apply_univ,
      Classical.volume_openCube_side _ hs, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  let : IsProbabilityMeasure η := hprob hR
  let : IsProbabilityMeasure θ := hprob hr
  have hG : Measurable G := measurable_const.add (Lp.stronglyMeasurable F).measurable
  have hG₂ : MemLp G 2 P.toMeasure := by
    change MemLp ((fun _ : ShellSequence d => HilbertVec.ofVec e) +
      (F : ShellSequence d → HilbertVec d)) 2 P.toMeasure
    exact (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hEn : MemLp (fun ω => eLpNorm (shellRealization G ω) 2 η) 4 P.toMeasure := by
    have he : (fun ω => eLpNorm (shellRealization G ω) 2 η) =ᵐ[P.toMeasure]
        fun ω => ENNReal.ofReal (E ω) := by
      filter_upwards [ae_memLp_two_shellRealization hP hG hG₂ η] with ω hω
      let Q := openCube (0 : Vec d) R
      have hvol : volume Q = ENNReal.ofReal (R ^ d) := Classical.volume_openCube_side _ hR
      have hpos : 0 < volume Q := by rw [hvol]; positivity
      have htop : volume Q ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
      have hη : η = Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn Q := by
        rw [normalizedVolumeMeasureOn_def, hvol, ← ENNReal.ofReal_inv_of_pos (pow_pos hR _)]
        exact necas_cube_measure_eq_restrict _ hR
      have hres : volume.restrict Q = volume Q • η := by
        rw [hη, normalizedVolumeMeasureOn_def, smul_smul,
          ENNReal.mul_inv_cancel hpos.ne' htop, one_smul]
      have hnorm := hω.norm.of_measure_le_smul htop hres.le
      have hEω := normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hpos htop hnorm
      change eLpNorm (shellRealization G ω) 2 η = ENNReal.ofReal
        (normalizedL2On Q (fun x => ‖shellRealization G ω x‖))
      rw [hEω, ← hη, eLpNorm_norm _ hω.aestronglyMeasurable,
        ENNReal.ofReal_toReal hω.eLpNorm_lt_top.ne]
    have hm : AEStronglyMeasurable (fun ω => ENNReal.ofReal (E ω)) P.toMeasure :=
      hE.aemeasurable.ennreal_ofReal.aestronglyMeasurable
    refine (hE.of_le_enorm hm ?_).ae_eq he.symm
    exact Filter.Eventually.of_forall fun ω => by
      simp only [enorm_eq_self, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  let b := ENNReal.ofReal ((r ^ d)⁻¹ * R ^ d)
  have hsmall : θ ≤ b • η := by
    have hsub : openCube (0 : Vec d) r ⊆ openCube 0 R := by
      rw [Classical.openCube_eq_supBall _ hr, Classical.openCube_eq_supBall _ hR]
      exact Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    change necasCubeMeasure (0 : Vec d) r ≤ b • necasCubeMeasure (0 : Vec d) R
    rw [necas_cube_measure_eq_restrict _ hr, necas_cube_measure_eq_restrict _ hR, smul_smul,
      show b * ENNReal.ofReal ((R ^ d)⁻¹) = ENNReal.ofReal ((r ^ d)⁻¹) by
        dsimp only [b]
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
          mul_inv_cancel₀ (by positivity), mul_one]]
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl ((Measure.restrict_mono hsub le_rfl) s)
  let Y (ω : ShellSequence d) := eLpNorm (shellRealization G ω) 2 θ
  have hYmeas : AEStronglyMeasurable Y P.toMeasure := by
    have h := (measurable_shellRealization (hG.enorm.pow_const (2 : ℝ))).lintegral_prod_right' (ν := θ)
    convert (h.pow_const (1 / 2 : ℝ)).aestronglyMeasurable using 1
    funext ω
    have hm : Measurable (shellRealization G ω) :=
      (measurable_shellRealization hG).comp measurable_prodMk_left
    dsimp only [Y]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
    rfl
  have hY : MemLp Y 4 P.toMeasure := by
    have hb : b ^ (1 / (2 : ℝ≥0∞)).toReal < ⊤ := ENNReal.rpow_lt_top_of_nonneg
      (by positivity) ENNReal.ofReal_ne_top
    refine memLp_iff.mpr ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4 hYmeas ?_).trans_lt
      (ENNReal.mul_lt_top hb hEn.eLpNorm_lt_top))
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Y, enorm_eq_self, smul_eq_mul] using
        (eLpNorm_le_of_measure_le_smul hsmall (f := shellRealization G ω) (p := 2))
  let C (ω : ShellSequence d) := skewSupNorm (openCube 0 1) (κ ω)
  have hC : MemLp C 4 P.toMeasure := by
    simpa only [C, memLp_iff, ENNReal.ofReal_ofNat] using hκ.2.2.2.2.1 4 (by norm_num)
  refine reinsertion_stationary_flux_memLp hP hκ ν θ hG hC ?_ hY
  refine Filter.Eventually.of_forall fun ω => ?_
  have hθ : ∀ᵐ x ∂θ, x ∈ openCube (0 : Vec d) r := by
    change ∀ᵐ x ∂necasCubeMeasure (0 : Vec d) r, x ∈ openCube (0 : Vec d) r
    rw [necas_cube_measure_eq_restrict _ hr]
    exact (Measure.ae_smul_measure_le _)
      (ae_restrict_mem (Classical.openCube_eq_supBall _ hr ▸ Metric.isOpen_ball.measurableSet))
  filter_upwards [hθ] with x hx
  have hx' : x ∈ openCube (0 : Vec d) 1 := by
    rw [Classical.openCube_eq_supBall _ hr] at hx
    rw [Classical.openCube_eq_supBall _ (by norm_num : (0 : ℝ) < 1)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) hx
  have hc : Continuous (fun x => matrixOperatorNorm (κ ω x)) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm.comp (hκ.2.1 ω)
  have hcomp : IsCompact (closure (openCube (0 : Vec d) 1)) := by
    rw [Classical.openCube_eq_supBall _ (by norm_num : (0 : ℝ) < 1)]
    exact Metric.isBounded_ball.isCompact_closure
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  have hbdd : BddAbove (Set.range fun x : openCube (0 : Vec d) 1 => matrixOperatorNorm (κ ω x)) :=
    ⟨M, by
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self _).trans (hM x (subset_closure x.2))⟩
  exact le_ciSup hbdd ⟨x, hx'⟩

end SpontaneousStochasticity.Reinsert
