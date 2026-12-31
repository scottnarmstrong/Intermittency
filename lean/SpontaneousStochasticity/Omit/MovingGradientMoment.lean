module

public import SpontaneousStochasticity.Omit.MovingGradientBound
public import SpontaneousStochasticity.Omit.SpatialMoment
import SpontaneousStochasticity.Omit.SlopeErrorMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The common order-six majorant of the moving-average gradient -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Combine the order-eight box and base projection errors with the
order-24 slopes and the comparison oscillation on the large cube. -/
theorem omission_moving_gradient_moment {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (a b : ℤ) (e : Vec d) (F G : ShellGradientL2 P)
    (Fᵢ : Fin d → ShellGradientL2 P) {A C₀ C₁ C₂ : ℝ} (hA : 0 ≤ A) (hC₂ : 0 ≤ C₂)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ b)
    let p : ShellSequence d → Vec d := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b G ω).toVec
    let V₀ : ShellSequence d → HilbertVec d := fun ω => omissionBoxAverage hP a F ω - G ω
    (MemLp V₀ 8 P.toMeasure ∧ eLpNorm V₀ 8 P.toMeasure ≤ ENNReal.ofReal C₀) →
    (∀ i, MemLp (⇑(omissionBoxAverage hP a (Fᵢ i))) 8 P.toMeasure ∧
      eLpNorm (⇑(omissionBoxAverage hP a (Fᵢ i))) 8 P.toMeasure ≤ ENNReal.ofReal C₂) →
    (∀ i, MemLp (fun ω => p ω i) 24 P.toMeasure ∧
      eLpNorm (fun ω => p ω i) 24 P.toMeasure ≤ ENNReal.ofReal A) →
    ∀ V₁ : ShellSequence d → ℝ, MemLp V₁ 6 P.toMeasure → eLpNorm V₁ 6 P.toMeasure ≤ ENNReal.ofReal C₁ →
    (∀ᵐ ω ∂P.toMeasure, normalizedL2On U (fun x =>
      ‖shellRealization G ω x - omissionBoxAverage hP b G ω‖) ≤ V₁ ω) →
    ∃ V : ShellSequence d → ℝ, MemLp V 6 P.toMeasure ∧
      eLpNorm V 6 P.toMeasure ≤ ENNReal.ofReal (C₀ + C₁ + (d : ℝ) * (A * C₂)) ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ v : H1Function U,
        (v.grad =ᵐ[volume.restrict U] fun x =>
          blockGradientRealization e (omissionBoxAverage hP a F) ω x -
            ∑ i, p ω i • blockGradientRealization (basisVec i) (omissionBoxAverage hP a (Fᵢ i)) ω x) →
        normalizedL2On U (fun x => ‖HilbertVec.ofVec (v.grad x)‖) ≤ V ω := by
  intro U p V₀ h₀ h₂ hp V₁ h₁ h₁n h₁pt
  let D₀ := fun ω => normalizedL2On U (fun x => ‖shellRealization V₀ ω x‖)
  let B (i : Fin d) : ShellGradientL2 P := omissionBoxAverage hP a (Fᵢ i)
  let D (i : Fin d) := fun ω => normalizedL2On U (fun x => ‖shellRealization (B i) ω x‖)
  have hr : 0 < (3 : ℝ) ^ b := by positivity
  have hm₀ : Measurable V₀ := (Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable G).measurable
  have H₀ := omission_spatial_l2_moment hP hm₀ (by norm_num : (2 : ℝ) ≤ 8)
    (by simpa only [ENNReal.ofReal_ofNat] using h₀.1) 0 hr
  rw [ENNReal.ofReal_ofNat] at H₀
  have hD₀ : MemLp D₀ 6 P.toMeasure := H₀.1.mono_exponent (by norm_num)
  have hDn₀ : eLpNorm D₀ 6 P.toMeasure ≤ ENNReal.ofReal C₀ :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (6 : ℝ≥0∞) ≤ 8)).trans (H₀.2.trans h₀.2)
  have H (i : Fin d) : MemLp (D i) 8 P.toMeasure ∧ eLpNorm (D i) 8 P.toMeasure ≤ ENNReal.ofReal C₂ := by
    have H := omission_spatial_l2_moment hP (Lp.stronglyMeasurable (B i)).measurable (by norm_num : (2 : ℝ) ≤ 8)
      (by simpa only [ENNReal.ofReal_ofNat] using (h₂ i).1) 0 hr
    rw [ENNReal.ofReal_ofNat] at H
    exact ⟨H.1, H.2.trans (h₂ i).2⟩
  let : ENNReal.HolderTriple 24 8 6 := by
    have K : (24 : ℝ).HolderTriple 8 6 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using K.ennrealOfReal
  let W₂ := fun ω => ∑ i, |p ω i| * |D i ω|
  have ⟨hW₂, hW₂n⟩ := omission_slope_error_moment (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    (fun i ω => p ω i) D hA hC₂ (fun i => (hp i).1) (fun i => (H i).1) (fun i => (hp i).2) (fun i => (H i).2)
  let V := D₀ + V₁ + W₂
  refine ⟨V, (hD₀.add h₁).add hW₂, ?_, ?_⟩
  · have H₀ : eLpNorm (D₀ + V₁) 6 P.toMeasure ≤ eLpNorm D₀ 6 P.toMeasure + eLpNorm V₁ 6 P.toMeasure :=
      eLpNorm_add_le (by norm_num)
    have H₁ : eLpNorm V 6 P.toMeasure ≤ eLpNorm (D₀ + V₁) 6 P.toMeasure + eLpNorm W₂ 6 P.toMeasure :=
      eLpNorm_add_le (by norm_num)
    refine H₁.trans ((add_le_add (H₀.trans (add_le_add hDn₀ h₁n)) hW₂n).trans_eq ?_)
    rw [Fintype.card_fin, ← ENNReal.ofReal_add hC₀ hC₁, ← ENNReal.ofReal_add (add_nonneg hC₀ hC₁)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA hC₂))]
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    ((Classical.volume_openCube_side _ hr).trans_ne ENNReal.ofReal_ne_top)
  have hm (W : ShellGradientL2 P) := ae_memLp_two_shellRealization hP
    (Lp.stronglyMeasurable W).measurable (Lp.memLp W) (volume.restrict U)
  filter_upwards [h₁pt, hm (omissionBoxAverage hP a F), hm G, ae_all_iff.2 (fun i => hm (B i))]
    with ω h₁ω hFω hGω hBω
  intro v hv
  have hgrad := omission_moving_gradient_bound v.grad e (p ω)
    (shellRealization (omissionBoxAverage hP a F : ShellGradientL2 P) ω) (shellRealization G ω)
    (fun i => shellRealization (B i : ShellGradientL2 P) ω) hFω hGω hBω hv
  have hcenter (x : Vec d) : HilbertVec.ofVec e + shellRealization G ω x - HilbertVec.ofVec (p ω) =
      shellRealization G ω x - omissionBoxAverage hP b G ω := by
    have he : HilbertVec.ofVec (p ω) = HilbertVec.ofVec e + omissionBoxAverage hP b G ω :=
      HilbertVec.ofVec_toVec _
    rw [he]
    abel
  simp_rw [hcenter] at hgrad
  refine hgrad.trans (add_le_add (add_le_add le_rfl h₁ω) ?_)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)

end SpontaneousStochasticity.Omit
