module

public import QuenchedIntermittency.Flat.Analytic.Fredholm.Operators
public import QuenchedIntermittency.Flat.Analytic.Step1.Operator
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import IntermittentField.Second.Frac.Energy
import QuenchedIntermittency.Flat.Analytic.Step3.Energy
import QuenchedIntermittency.Flat.Analytic.Step3.Equation
import QuenchedIntermittency.Flat.Analytic.Step3.Gauge

/-! # Invertibility at positive viscosity

Proposition 9.2, Step 5. The homogeneous Fredholm equation gives a zero-trace
solution of the homogeneous perturbed Dirichlet equation. The zero-trace
estimate gives vanishing in L²(D), and Fredholm gives invertibility.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_eq_toReal_eLpNorm_div)
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- At each positive viscosity, the Step 1 solution operator for a uniformly
elliptic coefficient gives invertibility for every perturbation. -/
theorem qiflatC_isUnit_one_sub_finite
    (hd : 2 ≤ d) {a : CoeffField d} {ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a}
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 1 / 2 < θ)
    {R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    (hL : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ θ)
    (hR : ∀ g, ∃ v, QIS1Rep a ha C θ g v ∧ ∀ x : qiholder_Dbar d, R g x = v x)
    (h : SkewC2 d) : IsUnit (1 - qiflatA_T R h) := by
  obtain ⟨H, hH, hderiv⟩ := qiflatS3_exists_unit_skew h
  obtain ⟨_, _, hpert⟩ := qiflatS3_perturbed_gauge hd
  obtain ⟨hb, _, _⟩ := hpert h H hH a ha
  obtain ⟨_, _, hzero⟩ := qiflatS3_exists_l2_le d
  apply qiflatB_isUnit_one_sub_T hθ R hC hL h
  intro z hz
  obtain ⟨w, hw, hweq⟩ := qiflatS3_exists_perturbed_solution hR h H hH hderiv z
  rw [hz, sub_self, map_zero] at hweq
  have hnorm := hzero _ hb 0 w hweq
  simp only [norm_zero, mul_zero] at hnorm
  have hwLp := w.toH1Function.memL2
  rw [normalizedL2On_eq_toReal_eLpNorm_div hwLp, IntermittentField.sofrac_volume_cube,
    ENNReal.toReal_one, Real.sqrt_one, div_one] at hnorm
  have hw0 : w.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] 0 :=
    (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).1
      ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hnorm ENNReal.toReal_nonneg)
        |>.resolve_right hwLp.eLpNorm_ne_top)
  rw [hz] at hw
  have hc : Continuous (fun x ↦ z (qiflatS1_clamp x)) :=
    (qiholder_toBCF z.1).continuous.comp qiflatS1_continuous_clamp
  have he := qiflatS1_eqOn_closure hc.continuousOn continuousOn_const (hw.symm.trans hw0)
  apply qiflatA_ext
  intro x
  have hx : (x : Vec d) ∈ closure (cube (0 : Vec d) 0) := by
    rw [qiflatS1_closure_cube]
    exact x.2
  have hclamp : qiflatS1_clamp (x : Vec d) = x := Subtype.ext (qiflatS1_clamp_of_mem x.2)
  change z x = 0
  have hpoint := he hx
  change z (qiflatS1_clamp (x : Vec d)) = 0 at hpoint
  rwa [hclamp] at hpoint

end QuenchedIntermittency.Flat
