module

public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.sizeDelta
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.Local.Response.ForcingSize
import AZCondensed.Model.Solution.SlopeLinearity
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue

/-! Homogeneity of the two-level size in its affine loading. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay Algsuperdiff.Section4.Provider.Schauder
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

theorem harmonicCubeFun_smul_ae (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (c : ℝ) (e : Vec d) :
    harmonicCubeFun M z m ω (c • e) =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ c * harmonicCubeFun M z m ω e x) := by
  have h₀ := harmonicCubeFun_lin M z m ω 1 0 0
  simp only [one_smul, add_zero, one_mul] at h₀
  have hzero : harmonicCubeFun M z m ω 0 =ᵐ[volume.restrict (cube z m)] 0 :=
    h₀.mono fun x hx ↦ by
      change harmonicCubeFun M z m ω 0 x = 0
      dsimp only at hx
      linarith only [hx]
  filter_upwards [harmonicCubeFun_lin M z m ω c e 0, hzero] with x hx h0
  simpa only [add_zero, h0, Pi.zero_apply] using hx

theorem oscillationScaled_of_ae_const_mul (j : ℤ) {V : Set (Vec d)} {f g : Vec d → ℝ} (t : ℝ)
    (h : f =ᵐ[volume.restrict V] (fun x ↦ t * g x)) :
    oscillationScaled j V f = |t| * oscillationScaled j V g := by
  have havg : volumeAverage V f = t * volumeAverage V g := by
    unfold volumeAverage
    rw [integral_congr_ae h, integral_const_mul]
    ring
  unfold oscillationScaled
  rw [havg]
  have hL : normalizedL2On V (fun x ↦ f x - t * volumeAverage V g) =
      normalizedL2On V (fun x ↦ t * (g x - volumeAverage V g)) := by
    apply normalizedL2On_congr_ae
    filter_upwards [h] with x hx
    rw [hx, mul_sub]
  rw [hL, normalizedL2On_const_mul]
  ring

/-- Scaling the parent solution or changing its spatial representative changes
the centered forcing size only by the loading factor. -/
theorem centered_forcing_size_of_ae_const_mul (M : ABKModel d) (j : ℤ)
    {V : Set (Vec d)} {f g : Vec d → ℝ} (b : Vec d → Vec d) {c : ℝ} (hc : 0 ≤ c)
    (h : f =ᵐ[volume.restrict V] (fun x ↦ c * g x)) :
    sizeDelta M j V (fun x ↦ (f x - volumeAverage V f) • b x) =
      ENNReal.ofReal c * sizeDelta M j V (fun x ↦ (g x - volumeAverage V g) • b x) := by
  have havg : volumeAverage V f = c * volumeAverage V g := by
    unfold volumeAverage
    rw [integral_congr_ae h, integral_const_mul]
    ring
  have he : (fun x ↦ (f x - volumeAverage V f) • b x) =ᵐ[volume.restrict V]
      c • (fun x ↦ (g x - volumeAverage V g) • b x) := by
    filter_upwards [h] with x hx
    rw [hx, havg, ← mul_sub, Pi.smul_apply, smul_smul]
  rw [sizeDelta_congr_ae M j he, sizeDelta_nonneg_smul M j V hc]

/-- The two-level scalar defect and forcing size are homogeneous in the common
loading, including zero loading. -/
theorem twoLevel_size_nonneg_smul (M : ABKModel d) (m L : ℤ) (z : Vec d)
    (hV : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (e : Vec d)
    {c : ℝ} (hc : 0 ≤ c) :
    let V := cube z L
    let B : Vec d → Vec d := skewFieldDiv
      (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y)
    let N (ξ : Vec d) :=
      let u := harmonicCubeFun M 0 m ω ξ
      ENNReal.ofReal (oscillationScaled L V (twoLevelDifference M m L z ω ξ)) +
        sizeDelta M L V (fun x ↦ (u x - volumeAverage V u) • B x)
    N (c • e) = ENNReal.ofReal c * N e := by
  intro V B N
  have hparent := ae_mono (Measure.restrict_mono hV le_rfl) (harmonicCubeFun_smul_ae M 0 m ω c e)
  have hchild := harmonicCubeFun_smul_ae M z L ω c
    (matVecMul (freshPairMatrix M 0 z m L ω) e)
  have he : twoLevelDifference M m L z ω (c • e) =ᵐ[volume.restrict V]
      fun x ↦ c * twoLevelDifference M m L z ω e x := by
    filter_upwards [hparent, hchild] with x hp hx
    have hmat : matVecMul (freshPairMatrix M 0 z m L ω) (c • e) =
        c • matVecMul (freshPairMatrix M 0 z m L ω) e := Matrix.mulVec_smul _ _ _
    simp only [twoLevelDifference, hmat, hp, hx, Pi.sub_apply, mul_sub]
  have hm := oscillationScaled_of_ae_const_mul L c he
  change ENNReal.ofReal (oscillationScaled L V (twoLevelDifference M m L z ω (c • e))) + _ = _
  rw [hm, abs_of_nonneg hc, ENNReal.ofReal_mul hc, centered_forcing_size_of_ae_const_mul M L B hc hparent,
    mul_add]

end AZCondensed.Local.Response
