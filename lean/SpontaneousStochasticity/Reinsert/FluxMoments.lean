module

public import SpontaneousStochasticity.Grad.SkewFieldFlux
public import SpontaneousStochasticity.Grad.Realization
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.Holder

/-! # Square integrability of stationary fluxes from localized energy -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

private theorem reinsertion_stationary_two_norm {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    {J : ShellSequence d → HilbertVec d} (hJ : Measurable J) :
    eLpNorm J 2 P.toMeasure =
      eLpNorm (fun ω => eLpNorm (shellRealization J ω) 2 η) 2 P.toMeasure := by
  let μ := P.toMeasure
  let φ (ω : ShellSequence d) := ‖J ω‖ₑ ^ (2 : ℝ)
  let A (ω : ShellSequence d) := ∫⁻ y, φ (ShellField.translateSequence y ω) ∂η
  have hφ : Measurable φ := hJ.enorm.pow_const _
  have hA : Measurable A :=
    (measurable_shellRealization hφ).lintegral_prod_right'
  have hloc (ω : ShellSequence d) : eLpNorm (shellRealization J ω) 2 η = A ω ^ (1 / 2 : ℝ) := by
    have hm : Measurable (shellRealization J ω) :=
      (measurable_shellRealization hJ).comp measurable_prodMk_left
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable]
    rfl
  have hi : (∫⁻ ω, φ ω ∂μ) = ∫⁻ ω, A ω ∂μ := by
    let T := Function.uncurry (shellRealization (id : ShellSequence d → _))
    have hT : MeasurePreserving T (μ.prod η) μ := by
      refine ⟨measurable_shellRealization measurable_id, ?_⟩
      rw [map_shell_shift_prod hP η, measure_univ, one_smul]
    calc
      _ = ∫⁻ z, φ (T z) ∂(μ.prod η) := (hT.lintegral_comp hφ).symm
      _ = _ := lintegral_prod _ (hφ.comp hT.measurable).aemeasurable
  simp_rw [hloc]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hJ.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hA.pow_const (1 / 2 : ℝ)).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, enorm_eq_self, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  rw [← hi]

private theorem reinsertion_stationary_two_of_bound {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    {J : ShellSequence d → HilbertVec d} {L : ShellSequence d → ℝ}
    (hJ : Measurable J) (hL : MemLp L 2 P.toMeasure) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmaj : ∀ᵐ ω ∂P.toMeasure, eLpNorm (shellRealization J ω) 2 η ≤ ENNReal.ofReal (L ω)) :
    MemLp J 2 P.toMeasure := by
  have hA (ω : ShellSequence d) : Measurable (shellRealization J ω) :=
    (measurable_shellRealization hJ).comp measurable_prodMk_left
  have hNm : AEMeasurable (fun ω => eLpNorm (shellRealization J ω) 2 η) P.toMeasure := by
    have h := (measurable_shellRealization (hJ.enorm.pow_const (2 : ℝ))).lintegral_prod_right' (ν := η)
    convert (h.pow_const (1 / 2 : ℝ)).aemeasurable using 1
    funext ω
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hA ω).aestronglyMeasurable]
    rfl
  apply memLp_iff.mpr
  rw [reinsertion_stationary_two_norm hP η hJ]
  have hle := eLpNorm_mono_enorm_ae (p := 2) hNm.aestronglyMeasurable
    (g := L) (by
      filter_upwards [hmaj] with ω hw
      simpa only [enorm_eq_self, Real.enorm_of_nonneg (hL₀ ω)]
        using hw)
  exact hle.trans_lt hL.eLpNorm_lt_top

private theorem reinsertion_flux_slice_bound {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : IsStationarySkewField P κ ρ) (ν : ℝ) (η : Measure (Vec d))
    {G : ShellSequence d → HilbertVec d}
    (hJ : Measurable (shellSkewFlux ν κ G)) (ω : ShellSequence d) (C : ℝ)
    (hw : ∀ᵐ x ∂η, matrixOperatorNorm (κ ω x) ≤ C)
    (hd : MemLp (shellRealization G ω) 2 η) :
    eLpNorm (shellRealization (shellSkewFlux ν κ G) ω) 2 η ≤
      ENNReal.ofReal ((‖ν‖ + ‖C‖) * (eLpNorm (shellRealization G ω) 2 η).toReal) := by
  have hm := (measurable_shellRealization hJ).comp (measurable_prodMk_left (x := ω))
  rw [ENNReal.ofReal_mul (show 0 ≤ ‖ν‖ + ‖C‖ by positivity),
    ENNReal.ofReal_toReal hd.eLpNorm_ne_top]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable ?_ 2
  filter_upwards [hw] with x hx
  let V := shellRealization G ω x
  have he : shellSkewOperator κ (ShellField.translateSequence x ω) =
      matToHilbertOperator d (κ ω x) := by
    rw [shellSkewOperator, hκ.2.2.2.1, zero_add]
  change ‖ν • V + shellSkewOperator κ (ShellField.translateSequence x ω) V‖ ≤
    (‖ν‖ + ‖C‖) * ‖V‖
  rw [he, add_mul]
  have hmat : ‖matToHilbertOperator d (κ ω x)‖ ≤ ‖C‖ :=
    hx.trans (le_abs_self _)
  exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) <|
    ((matToHilbertOperator d (κ ω x)).le_opNorm V).trans
      (mul_le_mul_of_nonneg_right hmat (norm_nonneg _)))

/-- A random local coefficient bound in order four and a local gradient
energy in order four give a square-integrable stationary flux at the origin.
This is the stationarity and Hölder step in sections/05-contraction.tex:354. -/
theorem reinsertion_stationary_flux_memLp {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : IsStationarySkewField P κ ρ) (ν : ℝ)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    {G : ShellSequence d → HilbertVec d} (hG : Measurable G)
    {C : ShellSequence d → ℝ} (hC : MemLp C 4 P.toMeasure)
    (hbound : ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂η, matrixOperatorNorm (κ ω x) ≤ C ω)
    (hD : MemLp (fun ω => eLpNorm (shellRealization G ω) 2 η) 4 P.toMeasure) :
    MemLp (shellSkewFlux ν κ G) 2 P.toMeasure := by
  let J := shellSkewFlux ν κ G
  let D (ω : ShellSequence d) := eLpNorm (shellRealization G ω) 2 η
  let B (ω : ShellSequence d) := ‖ν‖ + ‖C ω‖
  have hJ : Measurable J := (stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩)
    ν (stronglyMeasurable_shellSkewOperator hκ) hG.stronglyMeasurable).measurable
  have hB : MemLp B 4 P.toMeasure := (memLp_const ‖ν‖).add hC.norm
  have hD' : MemLp (fun ω => (D ω).toReal) 4 P.toMeasure := by
    have hm : AEStronglyMeasurable (fun ω => (D ω).toReal) P.toMeasure :=
      (hD.aestronglyMeasurable.aemeasurable.ennreal_toReal).aestronglyMeasurable
    apply hD.of_le_enorm hm
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
      exact ENNReal.ofReal_toReal_le
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : (4 : ℝ).HolderTriple 4 2 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  have hBD : MemLp (fun ω => B ω * (D ω).toReal) 2 P.toMeasure := hB.fun_mul (r := 2) hD'
  have hmaj : ∀ᵐ ω ∂P.toMeasure,
      eLpNorm (shellRealization J ω) 2 η ≤ ENNReal.ofReal (B ω * (D ω).toReal) := by
    have hG₂ : MemLp G 2 P.toMeasure := memLp_iff.mpr
      ((reinsertion_stationary_two_norm hP η hG).trans_lt
        (MemLp.mono_exponent hD (by norm_num : (2 : ℝ≥0∞) ≤ 4)).eLpNorm_lt_top)
    filter_upwards [hbound, ae_memLp_two_shellRealization hP hG hG₂ η] with ω hw hd
    exact reinsertion_flux_slice_bound hκ ν η hJ ω _ hw hd
  exact reinsertion_stationary_two_of_bound hP η hJ hBD
    (fun ω => mul_nonneg (by positivity) ENNReal.toReal_nonneg) hmaj

end SpontaneousStochasticity.Reinsert
