module

public import SpontaneousStochasticity.Energy.SpatialMoments
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Square integrability of the true flux before mollification -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Blocks Grad Interfaces.Energy
open scoped ENNReal

private theorem energy_square_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : MemLp (fun ω => f ω ^ (2 : ℕ)) 2 μ := by
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : (4 : ℝ).HolderTriple 4 2 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  have h := hf.smul (r := 2) hf
  change MemLp (fun ω => f ω * f ω) 2 μ at h
  simpa only [pow_two] using h

private theorem energy_flux_norm_le {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : IsStationarySkewField P κ ρ) (ν : ℝ) (hν : 0 ≤ ν) (G : ShellSequence d → HilbertVec d)
    (ω : ShellSequence d) {x : Vec d} (hx : x ∈ openCube (0 : Vec d) 1) :
    ‖shellRealization (shellSkewFlux ν κ G) ω x‖ ≤
      (ν + skewSupNorm (openCube (0 : Vec d) 1) (κ ω)) * ‖shellRealization G ω x‖ := by
  let U := openCube (0 : Vec d) 1
  have hc : IsCompact (closure U) := by
    rw [show U = openCube (0 : Vec d) 1 from rfl, Classical.closure_openCube_eq_supClosedBall _ zero_lt_one]
    exact isCompact_closedBall _ _
  have hb : BddAbove (Set.range fun y : U => Homogenization.Book.Ch02.matrixOperatorNorm (κ ω y)) := by
    refine (hc.image (ShellField.continuous_matrixOperatorNorm.comp (hκ.2.1 ω))).bddAbove.mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y.1, subset_closure y.2, rfl⟩
  have hop : ‖shellSkewOperator κ (ShellField.translateSequence x ω)‖ ≤
      skewSupNorm U (κ ω) := by
    rw [norm_shellSkewOperator_eq_matrixOperatorNorm, hκ.2.2.2.1, zero_add]
    exact le_ciSup hb ⟨x, hx⟩
  let v := shellRealization G ω x
  change ‖ν • v + shellSkewOperator κ (ShellField.translateSequence x ω) v‖ ≤ _
  calc
    _ ≤ ‖ν • v‖ + ‖shellSkewOperator κ (ShellField.translateSequence x ω) v‖ := norm_add_le _ _
    _ ≤ ν * ‖v‖ + skewSupNorm U (κ ω) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hν]
      exact add_le_add_right (((shellSkewOperator κ (ShellField.translateSequence x ω)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) _
    _ = _ := by rw [add_mul]

/-- The order-64 top energy and the coefficient's fourth moment imply
square integrability of the true stationary flux. The argument integrates
on a cube contained in the unit cube and uses shift invariance to pass
back to the sample flux. It requires no pointwise higher gradient moment. -/
theorem block_true_flux_memLp_two {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ) (e : Vec d) (F : ShellGradientL2 P) (n : ℤ)
    (hD : MemLp (fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n))
      (blockGradientRealization e F ω)) 64 P.toMeasure) :
    MemLp (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) 2 P.toMeasure := by
  let r : ℝ := min (n : ℝ) 0
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ r)
  let η : Measure (Vec d) := volume.restrict Q
  have hQr : 0 < (3 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  have hQm : MeasurableSet Q := by
    change MeasurableSet (openCube (0 : Vec d) ((3 : ℝ) ^ r))
    rw [Classical.openCube_eq_supBall 0 hQr]
    exact Metric.isOpen_ball.measurableSet
  have hQv : volume Q = ENNReal.ofReal (((3 : ℝ) ^ r) ^ d) :=
    Classical.volume_openCube_side 0 hQr
  have hη : η Set.univ = volume Q := Measure.restrict_apply_univ _
  have hη0 : η Set.univ ≠ 0 := by
    rw [hη, hQv]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hQr _)).ne'
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr (hQv.trans_ne ENNReal.ofReal_ne_top)
  have hQU : Q ⊆ openCube (0 : Vec d) 1 := by
    change openCube (0 : Vec d) ((3 : ℝ) ^ r) ⊆ _
    rw [Classical.openCube_eq_supBall 0 hQr, Classical.openCube_eq_supBall 0 zero_lt_one]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (min_le_right _ _))
        (by norm_num))
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let Φ := shellSkewFlux ν κ G
  let Y (ω : ShellSequence d) := blockNormalizedEnergy ν σ Q (blockGradientRealization e F ω)
  let S (ω : ShellSequence d) := skewSupNorm (openCube (0 : Vec d) 1) (κ ω)
  have hS : MemLp S 4 P.toMeasure := memLp_iff.mpr (by
    simpa only [ENNReal.ofReal_ofNat] using hκ.2.2.2.2.1 4 (by norm_num))
  have hA : MemLp (fun ω => ν + S ω) 4 P.toMeasure := (memLp_const ν).add hS
  have hY64 : MemLp Y 64 P.toMeasure := by
    have hh := block_energy_apriori_moment hP ν σ e 0 F (min_le_left (n : ℝ) 0)
    dsimp only at hh
    rw [Real.rpow_intCast] at hh
    exact memLp_iff.mpr (hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD.eLpNorm_lt_top))
  have hY2 := energy_square_memLp (hY64.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 64))
  have hA2 := energy_square_memLp hA
  let : ENNReal.HolderTriple 2 2 1 := inferInstance
  have hi : Integrable (fun ω => (ν + S ω) ^ 2 * Y ω ^ 2) P.toMeasure :=
    memLp_one_iff_integrable.mp (hA2.smul (r := 1) hY2)
  let f (ω : ShellSequence d) := (ν + S ω) ^ 2 * ((volume Q).toReal * (σ / ν) * Y ω ^ 2)
  have hf : Integrable f P.toMeasure := by
    have h := hi.const_mul ((volume Q).toReal * (σ / ν))
    refine h.congr (ae_of_all _ fun ω => ?_)
    dsimp only [f]
    ring
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hGm : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hΦm : StronglyMeasurable Φ :=
    stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν
      (stronglyMeasurable_shellSkewOperator hκ) hGm
  have hbound : ∀ᵐ ω ∂P.toMeasure,
      (∫⁻ x, ENNReal.ofReal (‖shellRealization Φ ω x‖ ^ 2) ∂η) ≤ ENNReal.ofReal (f ω) := by
    filter_upwards [ae_memLp_two_shellRealization hP hGm.measurable hG η] with ω hω
    let A := (ν + S ω) ^ (2 : ℕ)
    have hA0 : 0 ≤ A := sq_nonneg _
    have hsq : ∀ᵐ x ∂η, ENNReal.ofReal (‖shellRealization Φ ω x‖ ^ 2) ≤
        ENNReal.ofReal A * ENNReal.ofReal (‖shellRealization G ω x‖ ^ 2) := by
      refine ae_restrict_of_forall_mem hQm fun x hx => ?_
      rw [← ENNReal.ofReal_mul hA0, ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (energy_flux_norm_le hκ ν hν.le G ω (hQU hx)) 2)
    have hiG := (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).mp hω
    have havg : (∫ x, ‖shellRealization G ω x‖ ^ 2 ∂η) =
        (volume Q).toReal * (σ / ν) * Y ω ^ 2 := by
      dsimp only [Y]
      rw [block_normalized_energy_sq (div_nonneg hν.le hσ.le)]
      unfold volumeAverage
      have hvol : (volume Q).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨by rwa [← hη], hQv.trans_ne ENNReal.ofReal_ne_top⟩
      change ∫ x, ‖shellRealization G ω x‖ ^ 2 ∂η = _
      change _ = _ * (_ / _) * ((_ / _) *
        ((volume Q).toReal⁻¹ * ∫ x, ‖shellRealization G ω x‖ ^ 2 ∂η))
      field_simp
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal A * ENNReal.ofReal (‖shellRealization G ω x‖ ^ 2) ∂η :=
        lintegral_mono_ae hsq
      _ = _ := by
        rw [lintegral_const_mul'' _ (hiG.aestronglyMeasurable.aemeasurable.ennreal_ofReal),
          ← ofReal_integral_eq_lintegral_ofReal hiG (ae_of_all _ fun _ => sq_nonneg _),
          havg, ← ENNReal.ofReal_mul hA0]
  let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hm : Measurable (fun ω => ENNReal.ofReal (‖Φ ω‖ ^ 2)) :=
    (hΦm.measurable.norm.pow_const _).ennreal_ofReal
  have hprod : (∫⁻ p, ENNReal.ofReal (‖Φ (T p)‖ ^ 2) ∂P.toMeasure.prod η) < ∞ := by
    change (∫⁻ p, ((fun ω => ENNReal.ofReal (‖Φ ω‖ ^ 2)) ∘ T) p ∂P.toMeasure.prod η) < ∞
    rw [lintegral_prod _ (hm.comp hT).aemeasurable]
    exact ((lintegral_mono_ae hbound).trans (lintegral_ofReal_le_lintegral_enorm f)).trans_lt
      hf.hasFiniteIntegral
  have hp := (lintegral_map (μ := P.toMeasure.prod η) hm hT).trans_lt hprod
  rw [map_shell_shift_prod hP η, lintegral_smul_measure, smul_eq_mul] at hp
  have hfin : (∫⁻ ω, ENNReal.ofReal (‖Φ ω‖ ^ 2) ∂P.toMeasure) < ∞ := by
    by_contra! ht
    rw [top_unique ht, ENNReal.mul_top hη0] at hp
    exact lt_irrefl ∞ hp
  apply (memLp_two_iff_integrable_sq_norm hΦm.aestronglyMeasurable).mpr
  refine ⟨hΦm.aestronglyMeasurable.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hnon (ω : ShellSequence d) : 0 ≤ ‖Φ ω‖ ^ (2 : ℕ) := sq_nonneg _
  simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnon _)] using hfin

end SpontaneousStochasticity.Energy
