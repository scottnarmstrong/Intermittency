module

public import SpontaneousStochasticity.Omit.BoxPairMean
public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Grad.PotentialSpace

/-! # Restoring the affine slopes in the comparison-field covariance -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat
open Algsuperdiff.Section4.Support
open scoped ENNReal InnerProductSpace

private theorem omission_full_pair_zero_mean {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F H : ShellGradientL2 P)
    (hF : (∫ ω, F ω ∂P.toMeasure) = 0)
    (hH : (∫ ω, H ω ∂P.toMeasure) = 0) :
    ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ =
      ‖HilbertVec.ofVec e‖ ^ 2 + ⟪F, H⟫_ℝ := by
  let k := Lp.const 2 P.toMeasure (HilbertVec.ofVec e)
  have he : ⟪k, H⟫_ℝ = 0 := by
    rw [L2.inner_def]
    calc
      _ = ∫ ω, ⟪HilbertVec.ofVec e, H ω⟫_ℝ ∂P.toMeasure := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const (p := 2) P.toMeasure (HilbertVec.ofVec e)] with ω hω
        rw [hω, Function.const_apply]
      _ = _ := by
        rw [integral_inner ((Lp.memLp H).integrable one_le_two), hH, inner_zero_right]
  have he' : ⟪F, k⟫_ℝ = 0 := by
    rw [real_inner_comm, L2.inner_def]
    calc
      _ = ∫ ω, ⟪HilbertVec.ofVec e, F ω⟫_ℝ ∂P.toMeasure := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const (p := 2) P.toMeasure (HilbertVec.ofVec e)] with ω hω
        rw [hω, Function.const_apply]
      _ = _ := by
        rw [integral_inner ((Lp.memLp F).integrable one_le_two), hF, inner_zero_right]
  have hk : ⟪k, k⟫_ℝ = ‖HilbertVec.ofVec e‖ ^ 2 := by
    rw [L2.inner_def]
    calc
      _ = ∫ _ω : ShellSequence d, ⟪HilbertVec.ofVec e, HilbertVec.ofVec e⟫_ℝ ∂P.toMeasure := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const (p := 2) P.toMeasure (HilbertVec.ofVec e)] with ω hω
        rw [hω, Function.const_apply]
      _ = _ := by simp
  change ⟪k + F, k + H⟫_ℝ = _
  rw [inner_add_left, inner_add_right, inner_add_right, he, he', hk, add_zero, zero_add]

/-- The box-averaged full-gradient pairing has the same covariance
correction as the mean-zero comparison correctors. -/
theorem omission_full_box_slope_error {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (n : ℤ) (e : Vec d) (F H : ShellGradientL2 P)
    (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hH : H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    {V : ShellSequence d → ℝ} (hV : MemLp V 2 P.toMeasure)
    (h : ∀ᵐ ω ∂P.toMeasure, normalizedL2On (openCube (0 : Vec d) ((3 : ℝ) ^ n))
      (fun x => ‖shellRealization F ω x - omissionBoxAverage hP n F ω‖) ≤ V ω) :
    let Fbar := stationaryFullGradient P e (omissionBoxAverage hP n F)
    let Hbar := stationaryFullGradient P e (omissionBoxAverage hP n H)
    ENNReal.ofReal |⟪Fbar, Hbar⟫_ℝ -
      ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ| ≤
        eLpNorm V 2 P.toMeasure * eLpNorm H 2 P.toMeasure := by
  intro Fbar Hbar
  have hF0 := integral_eq_zero_of_mem_shellPotentialSpace hP hF
  have hH0 := integral_eq_zero_of_mem_shellPotentialSpace hP hH
  have hBF := (omissionBoxAverage_integral hP n F).trans hF0
  have hBH := (omissionBoxAverage_integral hP n H).trans hH0
  have h₁ := omission_full_pair_zero_mean e (omissionBoxAverage hP n F) (omissionBoxAverage hP n H) hBF hBH
  have h₂ := omission_full_pair_zero_mean e F H hF0 hH0
  change ENNReal.ofReal |⟪stationaryFullGradient P e (omissionBoxAverage hP n F),
    stationaryFullGradient P e (omissionBoxAverage hP n H)⟫_ℝ - _| ≤ _
  rw [h₁, h₂, add_sub_add_left_eq_sub]
  exact omission_box_slope_pair_error hP n F H hV h

end SpontaneousStochasticity.Omit
