module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Oscillation.Limit.Lip
import IntermittentField.Inviscid.Bridge.Measurability

/-!
# Measurability of `ω ↦ M(U; u^ν_0[ξ])` (08:180)

For fixed `ν > 0`, `ω ↦ M(U; u^ν_0[ξ](ω))` is the composition of the strongly measurable
`ω ↦ solutionZeroTrace` (`ivbridge_measurable_solution`) with `h ↦ M(U; ℓ_ξ + toL2 h)`, which is
Lipschitz in `L²(□_0)` (`exosc_oscillation_sub_le`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support

namespace IntermittentField

variable {d : ℕ}

/-- A continuous function is in `L²` of a bounded measurable set. -/
theorem exosc_memLp_of_continuous {U : Set (Vec d)} (hm : MeasurableSet U) (hU : Bornology.IsBounded U)
    {g : Vec d → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict U) := by
  obtain ⟨B, hB⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.measure_lt_top⟩
  exact MemLp.of_bound hg.aestronglyMeasurable B
    ((ae_restrict_mem hm).mono fun x hx ↦ hB x (subset_closure hx))

/-- `h ↦ M(U; ℓ_ξ + h)` is continuous on `L²(V)`, for a measurable `U ⊆ V` of positive volume. -/
theorem exosc_continuous_oscillation [NeZero d] {V U : Set (Vec d)} (hm : MeasurableSet U)
    (hU : Bornology.IsBounded U) (hpos : 0 < (volume U).toReal) (hsub : U ⊆ V) (ξ : Vec d) (l : ℤ) :
    Continuous fun h : Lp ℝ 2 (volume.restrict V) ↦
      cubeOscillation U l (fun x ↦ vecDot ξ x + h x) := by
  have hfin : volume U ≠ ⊤ := hU.measure_lt_top.ne
  have hℓ : Continuous fun x : Vec d ↦ vecDot ξ x := by
    unfold vecDot; fun_prop
  have hmem (h : Lp ℝ 2 (volume.restrict V)) :
      MemLp (fun x ↦ h x) 2 (volume.restrict U) :=
    (Lp.memLp h).mono_measure (Measure.restrict_mono_set _ hsub)
  refine (LipschitzWith.of_dist_le_mul (K := ((3 : ℝ) ^ (-l) / Real.sqrt (volume U).toReal).toNNReal)
    fun a b ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  refine (exosc_oscillation_sub_le hm hpos hfin l (f := fun x ↦ vecDot ξ x + a x)
    (g := fun x ↦ vecDot ξ x + b x) ((exosc_memLp_of_continuous hm hU hℓ).add (hmem a))
    ((exosc_memLp_of_continuous hm hU hℓ).add (hmem b))).trans ?_
  have hab : MemLp (fun x ↦ a x - b x) 2 (volume.restrict U) := (hmem a).sub (hmem b)
  have hnorm : (eLpNorm (fun x ↦ a x - b x) 2 (volume.restrict U)).toReal ≤ ‖a - b‖ := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp (a - b)).eLpNorm_lt_top.ne ?_
    calc eLpNorm (fun x ↦ a x - b x) 2 (volume.restrict U)
        ≤ eLpNorm (fun x ↦ a x - b x) 2 (volume.restrict V) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub)
      _ = eLpNorm (⇑(a - b)) 2 (volume.restrict V) :=
          eLpNorm_congr_ae (Lp.coeFn_sub a b).symm
  rw [show (fun x ↦ vecDot ξ x + a x - (vecDot ξ x + b x)) = fun x ↦ a x - b x by funext x; ring,
    normalizedL2On_eq_toReal_eLpNorm_div hab, Real.coe_toNNReal _ (by positivity), mul_div_assoc',
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (zpow_nonneg (by norm_num) _))
    (Real.sqrt_nonneg _)

/-- For fixed `ν`, `ω ↦ M(U; u^ν_0[ξ])` is measurable. -/
theorem exosc_measurable_oscillation [NeZero d] {U : Set (Vec d)} (hm : MeasurableSet U)
    (hU : Bornology.IsBounded U) (hpos : 0 < (volume U).toReal) (hsub : U ⊆ cube 0 0) (ξ : Vec d) (l : ℤ)
    (ν : {v : ℝ // 0 < v}) :
    Measurable fun ω : ℤ → ShellField d ↦ cubeOscillation U l (TwoLevel.solutionFun (cube 0 0)
      (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) := by
  have hs := ivbridge_measurable_solution (d := d) 0 ξ
  have hc := (exosc_continuous_oscillation (V := cube 0 0) hm hU hpos hsub ξ l).comp
    (ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) 0)).continuous
  exact (hc.comp_stronglyMeasurable (hs.comp_measurable (measurable_const.prodMk measurable_id))).measurable

end IntermittentField
