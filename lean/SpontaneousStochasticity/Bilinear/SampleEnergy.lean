module

public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Sample energy and the deterministic paired bound -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

private theorem bounded_load_norm_sq {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : ScalarL2 (openCube z r))
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    ‖f‖ ^ 2 ≤ (volume (openCube z r)).toReal *
      (eLpNorm f ∞ (volume.restrict (openCube z r))).toReal ^ 2 := by
  let Q := openCube z r
  let π := volume.restrict Q
  let A := eLpNorm f ∞ π
  have hπ : π univ ≠ ⊤ := by
    rw [show π univ = volume Q from Measure.restrict_apply_univ Q, Classical.volume_openCube_side z hr]
    exact ENNReal.ofReal_ne_top
  have hA : A ≠ ⊤ := hf.eLpNorm_ne_top
  have hb : eLpNorm f 2 π ≤ A * (π univ) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_top, inv_zero, sub_zero, one_div] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ∞) le_top
        hf.aestronglyMeasurable)
  have hc := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hA (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hπ)) hb
  dsimp only [π] at hc
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    Measure.restrict_apply_univ, ← Lp.norm_def] at hc
  calc
    ‖f‖ ^ 2 ≤ (A.toReal * Real.sqrt (volume Q).toReal) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]

/-- The energy estimate on each regular sample, with the exact factor
`1 / (4 * lam)` and normalization of sections/06-rate.tex:342. -/
theorem bilinear_sample_energy {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (ν lam : Ioi (0 : ℝ))
    (f : ScalarL2 (openCube z r))
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    let Q := openCube z r
    let u := killedResolvent hγ j z r ν.property lam.property.le f
    (ν : ℝ) * ‖gradient u‖ ^ 2 ≤
      (volume Q).toReal * (eLpNorm f ∞ (volume.restrict Q)).toReal ^ 2 /
        (4 * lam : ℝ) := by
  intro Q u
  have he := ((Diffres.killedResolvent_viscosity hγ j z r lam.property f f).2
    ν ν.property).2
  exact he.trans (div_le_div_of_nonneg_right (bounded_load_norm_sq z hr f hf) (mul_nonneg (by norm_num) lam.property.le))

/-- The two sample energy inequalities give the uniform Cauchy–Schwarz
bound for the viscosity-weighted pairing in sections/06-rate.tex:348. -/
theorem bilinear_sample_pairing_le {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (ν lam : Ioi (0 : ℝ))
    (f g : ScalarL2 (openCube z r))
    (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    (hg : MemLp g ∞ (volume.restrict (openCube z r))) :
    let Q := openCube z r
    let u := killedResolvent hγ j z r ν.property lam.property.le f
    let v := killedResolvent hγ (killedNegateSample j) z r ν.property lam.property.le g
    |(ν : ℝ) * inner ℝ (gradient v) (gradient u)| ≤
      ((volume Q).toReal / (4 * lam : ℝ)) *
        (eLpNorm f ∞ (volume.restrict Q)).toReal *
        (eLpNorm g ∞ (volume.restrict Q)).toReal := by
  intro Q u v
  let A := (volume Q).toReal / (4 * lam : ℝ)
  let F := (eLpNorm f ∞ (volume.restrict Q)).toReal
  let G := (eLpNorm g ∞ (volume.restrict Q)).toReal
  have hA : 0 ≤ A := div_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) lam.property.le)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hν : 0 ≤ (ν : ℝ) := ν.property.le
  have hu : (ν : ℝ) * ‖gradient u‖ ^ 2 ≤ A * F ^ 2 := by
    simpa only [A, F, div_mul_eq_mul_div] using bilinear_sample_energy hγ j z hr ν lam f hf
  have hv : (ν : ℝ) * ‖gradient v‖ ^ 2 ≤ A * G ^ 2 := by
    simpa only [A, G, div_mul_eq_mul_div] using
      bilinear_sample_energy hγ (killedNegateSample j) z hr ν lam g hg
  have hp : (ν : ℝ) * (‖gradient v‖ * ‖gradient u‖) ≤ A * F * G := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = ((ν : ℝ) * ‖gradient u‖ ^ 2) * ((ν : ℝ) * ‖gradient v‖ ^ 2) := by ring
      _ ≤ (A * F ^ 2) * (A * G ^ 2) :=
        mul_le_mul hu hv (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_mul, abs_of_nonneg hν]
  exact (mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (gradient v) (gradient u))
    hν).trans hp

end SpontaneousStochasticity.Bilinear
