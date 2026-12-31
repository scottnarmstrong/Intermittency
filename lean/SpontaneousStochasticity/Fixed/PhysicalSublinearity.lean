module

public import SpontaneousStochasticity.Fixed.Sublinearity
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Flux.StationaryTest
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding

/-! # The sublinearity limit in the physical triadic norms -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Filter Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise Topology

private theorem fixed_origin_cube_eq_dilate {d : ℕ} (j : ℤ) :
    openCube (0 : Vec d) ((3 : ℝ) ^ j) = (3 : ℝ) ^ j • openCube (0 : Vec d) 1 := by
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero,
    openCubeSet_originCube_eq_smul_originCube_zero, Ergodic.triadic_openUnitCube_eq]
  rfl

/-- The probability-one limit used in the affine iteration is the physical
normalized (L^2) oscillation of the stationary corrector. -/
theorem ae_fixed_stationary_potential_physical_sublinearity {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {V : Lp (HilbertVec d) 2 P.toMeasure} (hV : V ∈ Grad.shellPotentialSpace P m) :
    ∀ᵐ ω ∂P.toMeasure,
      ∀ w : Vec d → ℝ, (∀ M : ℕ+,
        MemScalarL2 (triadicCube d M) w ∧
        GradMemL2On (triadicCube d M) (fun x => (Grad.shellRealization V ω x).toVec) ∧
        HasWeakGradientOn (triadicCube d M) w (fun x => (Grad.shellRealization V ω x).toVec)) →
        Tendsto (fun n : ℕ => (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) *
          Classical.normalizedCubeOscillation (openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) w)
          atTop (𝓝 0) := by
  filter_upwards [ae_fixed_stationary_potential_sublinear hP hV] with ω hω
  intro w hw
  let Q₀ := openCube (0 : Vec d) 1
  let j (n : ℕ) : ℤ := ((n + 1 : ℕ) : ℤ)
  let R (n : ℕ) : ℝ := (3 : ℝ) ^ j n
  have htR : Tendsto R atTop atTop := by
    simpa only [R, j, zpow_natCast, Function.comp_def] using
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3 : ℝ) by norm_num)).comp
        (tendsto_add_atTop_nat 1)
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ((hω w hw).comp htR)
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr (fun n => ?_)
  let Q := openCube (0 : Vec d) (R n)
  have hR : 0 < R n := zpow_pos (by norm_num) _
  have hQ : Q = R n • Q₀ := fixed_origin_cube_eq_dilate (j n)
  let N : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
  let v : H1Function Q := ⟨w, fun x => (Grad.shellRealization V ω x).toVec,
    (hw N).1, (hw N).2.1, (hw N).2.2⟩
  let f (x : Vec d) := (R n)⁻¹ * (w (R n • x) - integralAverage (R n • Q₀) w)
  have hmem : MemLp f 2 (volumeMeasureOn Q₀) := by
    let : IsFiniteMeasure (volumeMeasureOn Q₀) := Flux.flux_finite_unitCube
    let vR := v.undilateSet hR hQ
    have hval : vR.toFun = fun x => (R n)⁻¹ * w (R n • x) :=
      funext (v.undilateSet_toFun hR hQ)
    have h := vR.memL2.sub (memLp_const ((R n)⁻¹ * integralAverage (R n • Q₀) w))
    rw [hval] at h
    convert h using 1
    funext x
    change (R n)⁻¹ * (w (R n • x) - integralAverage (R n • Q₀) w) =
      (R n)⁻¹ * w (R n • x) - (R n)⁻¹ * integralAverage (R n • Q₀) w
    exact mul_sub _ _ _
  have hvol : (volume Q₀).toReal = 1 := by
    rw [Classical.volume_openCube_side _ zero_lt_one]
    simp
  have hs : (eLpNorm f 2 (volumeMeasureOn Q₀)).toReal = normalizedL2On Q₀ f := by
    rw [normalizedL2On_eq_toReal_eLpNorm_div hmem, hvol, Real.sqrt_one, div_one]
  change (eLpNorm f 2 (volumeMeasureOn Q₀)).toReal =
    (3 : ℝ) ^ (-j n) * Classical.normalizedCubeOscillation Q w
  rw [hs, show (3 : ℝ) ^ (-j n) = (R n)⁻¹ from zpow_neg _ _]
  have havg : integralAverage (R n • Q₀) w = volumeAverage Q w := by
    rw [← hQ]
    rfl
  simp only [f, havg, normalizedL2On_const_mul, abs_of_nonneg (inv_nonneg.mpr hR.le),
    Classical.normalizedCubeOscillation]
  congr 1
  unfold normalizedL2On
  rw [show volumeAverage Q (fun x => (w x - volumeAverage Q w) ^ 2) =
      volumeAverage Q₀ (fun x => (w (R n • x) - volumeAverage Q w) ^ 2) by
    nth_rw 1 [hQ]
    exact Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hR Q₀ _]

/-- The sublinearity at the origin controls every fixed translated center.
The translated cube fits inside the next larger cube once its side exceeds
the distance of the center from the origin. -/
theorem fixed_physical_sublinearity_translate {d : ℕ} (z : Vec d) (r : ℤ)
    (w : Vec d → ℝ)
    (hw : ∀ n : ℕ, MemLp w 2 (volumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1)))))
    (ht : Tendsto (fun n : ℕ => (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) *
      Classical.normalizedCubeOscillation (openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1))) w)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (3 : ℝ) ^ (-(r + (n : ℤ))) *
      Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ (r + (n : ℤ)))) w)
      atTop (𝓝 0) := by
  let j (n : ℕ) := r + (n : ℤ)
  let R (n : ℕ) : ℝ := (3 : ℝ) ^ j n
  let U (n : ℕ) := openCube z (R n)
  let V (n : ℕ) := openCube (0 : Vec d) (3 * R n)
  have htJ : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k - r).toNat] with n hn
    dsimp only [j]
    omega
  have hJn : Tendsto (fun n => (j n).toNat) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact ((tendsto_atTop.1 htJ) (k : ℤ)).mono fun _ h => by omega
  have hJR : Tendsto R atTop atTop := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3 : ℝ) by norm_num)).comp hJn
    apply hh.congr'
    exact ((tendsto_atTop.1 htJ) 0).mono fun n hn => by
      change (3 : ℝ) ^ (j n).toNat = (3 : ℝ) ^ j n
      rw [← zpow_natCast, Int.toNat_of_nonneg hn]
  let K := 3 * Real.sqrt ((3 : ℝ) ^ d)
  have hlim := (tendsto_const_nhds (x := K)).mul (ht.comp hJn)
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (zpow_pos (by norm_num) _).le (normalizedL2On_nonneg (U n) _)) _ hlim
  filter_upwards [((tendsto_atTop.1 htJ) 0), ((tendsto_atTop.1 hJR) (dist z 0))] with n hn hz
  have hR : 0 < R n := zpow_pos (by norm_num) _
  have h3R : 0 < 3 * R n := by positivity
  have hVeq : V n = openCube (0 : Vec d) ((3 : ℝ) ^ ((j n).toNat + 1)) := by
    change openCube (0 : Vec d) (3 * R n) = _
    congr 1
    rw [pow_succ, ← zpow_natCast, Int.toNat_of_nonneg hn]
    exact mul_comm _ _
  have hUV : U n ⊆ V n := by
    change openCube z _ ⊆ openCube 0 _
    rw [Classical.openCube_eq_supBall z hR, Classical.openCube_eq_supBall _ h3R]
    intro x hx
    apply Metric.mem_ball.mpr
    have hh := (dist_triangle x z 0).trans_lt
      (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hx) hz)
    linarith only [hh]
  have hUm : MeasurableSet (U n) := by
    change MeasurableSet (openCube z _)
    rw [Classical.openCube_eq_supBall z hR]
    exact Metric.isOpen_ball.measurableSet
  have hvolU : volume (U n) = ENNReal.ofReal ((R n) ^ d) := Classical.volume_openCube_side z hR
  have hvolV : volume (V n) = ENNReal.ofReal ((3 * R n) ^ d) := Classical.volume_openCube_side _ h3R
  have hvolUr : (volume (U n)).toReal = (R n) ^ d := by rw [hvolU, ENNReal.toReal_ofReal (by positivity)]
  have hvolVr : (volume (V n)).toReal = (3 * R n) ^ d := by rw [hvolV, ENNReal.toReal_ofReal (by positivity)]
  have hratio : (volume (V n)).toReal / (volume (U n)).toReal = (3 : ℝ) ^ d := by
    rw [hvolUr, hvolVr, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne')]
  have hV : MemLp w 2 (volumeMeasureOn (V n)) := hVeq.symm ▸ hw (j n).toNat
  have hU : MemLp w 2 (volumeMeasureOn (U n)) :=
    hV.mono_measure (Measure.restrict_mono hUV le_rfl)
  let : IsFiniteMeasure (volumeMeasureOn (U n)) :=
    ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ, hvolU]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (volumeMeasureOn (V n)) :=
    ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ, hvolV]; exact ENNReal.ofReal_lt_top⟩
  have h := Algsuperdiff.Section4.Provider.Regularity.normalizedL2On_sub_average_le_of_subset
    hUV hUm (hvolUr.symm ▸ pow_pos hR _) (hvolU.trans_ne ENNReal.ofReal_ne_top)
    (hvolVr.symm ▸ pow_pos h3R _) (hU.integrable one_le_two) hU.integrable_sq
    (hV.sub (memLp_const (volumeAverage (V n) w))).integrable_sq
  rw [hratio] at h
  have hs : (3 : ℝ) ^ (-j n) = 3 * (3 : ℝ) ^ (-((((j n).toNat + 1 : ℕ)) : ℤ)) := by
    push_cast
    rw [Int.toNat_of_nonneg hn]
    conv_rhs => lhs; rw [← zpow_one (3 : ℝ)]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  change (3 : ℝ) ^ (-j n) * Classical.normalizedCubeOscillation (U n) w ≤ _
  rw [hs]
  calc
    _ ≤ (3 * (3 : ℝ) ^ (-((((j n).toNat + 1 : ℕ)) : ℤ))) *
        (Real.sqrt ((3 : ℝ) ^ d) * Classical.normalizedCubeOscillation (V n) w) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [hVeq]
      dsimp only [K, Function.comp_apply]
      ring

end SpontaneousStochasticity.Fixed
