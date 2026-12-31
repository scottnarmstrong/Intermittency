module

public import Algsuperdiff.Section4.Support.NormalizedL2
public import SpontaneousStochasticity.Classical.CubeGeometry
public import Algsuperdiff.Section4.Provider.Regularity.FractionalPoincare
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Mathlib.MeasureTheory.Integral.Prod

/-! # The oscillation from replacing a function by its moving box average -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

private theorem omission_prob_square_average {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have hi := hf.integrable (by norm_num)
  have hsq : Integrable (fun x => f x ^ (2 : ℕ)) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (p := 2) (by norm_num)
  have hnon : 0 ≤ ∫ x, f x ^ 2 - (2 * a) * f x + a ^ 2 ∂μ :=
    integral_nonneg fun x => by
      change 0 ≤ f x ^ 2 - (2 * a) * f x + a ^ 2
      nlinarith only [sq_nonneg (f x - a)]
  have hi' : Integrable (fun x => f x ^ 2 - (2 * a) * f x) μ := hsq.sub (hi.const_mul _)
  rw [integral_add hi' (integrable_const _), integral_sub hsq (hi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnon
  nlinarith only [hnon]

private theorem omission_moving_box_subset {d : ℕ} (z x : Vec d) {s : ℝ} (hs : 0 < s)
    (hx : x ∈ openCube z s) :
    openCube x s ⊆ openCube z (3 * s) := by
  intro y hy
  rw [Classical.openCube_eq_supBall _ hs] at hx hy
  rw [Classical.openCube_eq_supBall _ (by positivity)]
  have h := dist_triangle y x z
  exact Metric.mem_ball.mpr (by linarith only [h, hs, Metric.mem_ball.mp hx, Metric.mem_ball.mp hy])

private theorem omission_moving_average_measurable {d : ℕ} {u : Vec d → ℝ}
    (hu : Measurable u) {s : ℝ} (hs : 0 < s) :
    Measurable (fun x => volumeAverage (openCube x s) u) := by
  let B : Set (Vec d × Vec d) := {p | dist p.2 p.1 < s / 2}
  have hB : MeasurableSet B := measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have h : StronglyMeasurable (B.indicator (u ∘ Prod.snd)) :=
    ((hu.comp measurable_snd).indicator hB).stronglyMeasurable
  have he (x : Vec d) : volumeAverage (openCube x s) u = (s ^ d)⁻¹ *
      ∫ y, B.indicator (u ∘ Prod.snd) (x, y) := by
    unfold volumeAverage
    rw [Classical.volume_openCube_side _ hs, ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
    congr 1
    rw [← integral_indicator (by rw [Classical.openCube_eq_supBall _ hs]; exact Metric.isOpen_ball.measurableSet)]
    apply congrArg (fun f : Vec d → ℝ => ∫ y, f y)
    funext y
    rw [Classical.openCube_eq_supBall _ hs]
    rfl
  simp_rw [he]
  exact ((h.integral_prod_right').const_mul _).measurable

/-- Jensen on each moving box gives the factor `4 · 3^d` in the
normalized squared oscillation, sections/05-contraction.tex:265–267.
The square on the left is integrable. -/
theorem omission_moving_average_oscillation {d : ℕ} (z : Vec d) {s : ℝ} (hs : 0 < s)
    (u : Vec d → ℝ) (hu : Measurable u) (c : ℝ)
    (hL : MemLp (fun x => u x - c) 2 (volume.restrict (openCube z (3 * s)))) :
    let W := openCube z s
    let Z := openCube z (3 * s)
    let A := fun x => volumeAverage (openCube x s) u
    IntegrableOn (fun x => (u x - A x) ^ 2) W ∧
      volumeAverage W (fun x => (u x - A x) ^ 2) ≤ 4 * (3 : ℝ) ^ d *
        volumeAverage Z (fun x => (u x - c) ^ 2) := by
  intro W Z A
  let f := fun y => u y - c
  let g := fun y => f y ^ (2 : ℕ)
  let a := volumeAverage Z g
  let v : ℝ := s ^ d
  let w : ℝ := (3 * s) ^ d
  have hv : 0 < v := pow_pos hs _
  have hw : 0 < w := pow_pos (by positivity) _
  have hWV : volume W = ENNReal.ofReal v := Classical.volume_openCube_side _ hs
  have hZV : volume Z = ENNReal.ofReal w := Classical.volume_openCube_side _ (by positivity)
  have hWm : MeasurableSet W := by
    change MeasurableSet (openCube z s)
    rw [Classical.openCube_eq_supBall _ hs]
    exact Metric.isOpen_ball.measurableSet
  have hWZ : W ⊆ Z := fun x hx => omission_moving_box_subset z x hs hx (by
    rw [Classical.openCube_eq_supBall _ hs]; exact Metric.mem_ball_self (half_pos hs))
  let : IsFiniteMeasure (volume.restrict Z) := isFiniteMeasure_restrict.mpr (hZV.trans_ne ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr (hWV.trans_ne ENNReal.ofReal_ne_top)
  have hg : IntegrableOn g Z := by
    change Integrable (fun y => (u y - c) ^ (2 : ℕ)) (volume.restrict (openCube z (3 * s)))
    simpa only [Real.norm_eq_abs, sq_abs] using hL.integrable_norm_pow (p := 2) (by norm_num)
  have ha : 0 ≤ a :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun x => sq_nonneg (f x))
  have hmono (U : Set (Vec d)) (hUZ : U ⊆ Z) (hvol : volume U = ENNReal.ofReal v) :
      volumeAverage U g ≤ (3 : ℝ) ^ d * a := by
    have hI := setIntegral_mono_set hg (ae_of_all _ fun x => sq_nonneg (f x)) (ae_of_all _ hUZ)
    unfold a volumeAverage
    rw [hvol, hZV, ENNReal.toReal_ofReal hv.le, ENNReal.toReal_ofReal hw.le]
    refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hv.le)).trans_eq ?_
    have hscale : v⁻¹ = (3 : ℝ) ^ d * w⁻¹ := by
      dsimp only [v, w]
      rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos (by norm_num : (0 : ℝ) < 3) d).ne', one_mul]
    rw [hscale, mul_assoc]
  have hpoint (x : Vec d) (hx : x ∈ W) :
      (u x - A x) ^ 2 ≤ 2 * g x + 2 * ((3 : ℝ) ^ d * a) := by
    let U := openCube x s
    have hvol : volume U = ENNReal.ofReal v := Classical.volume_openCube_side _ hs
    have hUZ : U ⊆ Z := omission_moving_box_subset z x hs hx
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (hvol.trans_ne ENNReal.ofReal_ne_top)
    let μ := normalizedVolumeMeasureOn U
    let : IsProbabilityMeasure μ :=
      isProbabilityMeasure_normalizedVolumeMeasureOn (by rw [hvol]; exact ENNReal.ofReal_pos.mpr hv)
        (hvol.trans_ne ENNReal.ofReal_ne_top)
    have hfu : MemLp f 2 (volume.restrict U) :=
      hL.mono_measure (Measure.restrict_mono hUZ le_rfl)
    have hfm : MemLp f 2 μ := hfu.smul_measure (by rw [hvol]; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hv).ne')
    have hj := omission_prob_square_average hfm
    change (∫ x, f x ∂normalizedVolumeMeasureOn U) ^ 2 ≤
      ∫ x, g x ∂normalizedVolumeMeasureOn U at hj
    rw [Algsuperdiff.Section4.Provider.ExcessDecay.integral_normalizedVolumeMeasureOn,
      Algsuperdiff.Section4.Provider.ExcessDecay.integral_normalizedVolumeMeasureOn] at hj
    have hAvg : volumeAverage U f = A x - c := by
      change volumeAverage U (u - fun _ => c) = A x - c
      have hc : IntegrableOn (fun _ : Vec d => c) U := integrable_const c
      have hu' : IntegrableOn u U := (hfu.integrable (by norm_num)).add hc |>.congr
        (ae_of_all _ fun y => sub_add_cancel (u y) c)
      have hpos : (volume U).toReal ≠ 0 := by
        rw [hvol, ENNReal.toReal_ofReal hv.le]
        exact hv.ne'
      rw [volumeAverage_sub hu' hc, volumeAverage_const hpos]
    rw [hAvg] at hj
    have hA := hj.trans (hmono U hUZ hvol)
    change _ ≤ 2 * (u x - c) ^ 2 + _
    nlinarith only [hA, sq_nonneg ((u x - c) + (A x - c))]
  have hAm : Measurable A := omission_moving_average_measurable hu hs
  have hi : IntegrableOn (fun x => 2 * g x + 2 * ((3 : ℝ) ^ d * a)) W :=
    ((hg.mono_set hWZ).const_mul _).add (integrable_const _)
  have hpa : ∀ᵐ x ∂volume.restrict W, (u x - A x) ^ 2 ≤ 2 * g x + 2 * ((3 : ℝ) ^ d * a) :=
    ae_restrict_of_forall_mem hWm hpoint
  have hi' : IntegrableOn (fun x => (u x - A x) ^ 2) W := hi.mono'
    ((hu.sub hAm).pow_const _).aestronglyMeasurable
    (hpa.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hx)
  refine ⟨hi', ?_⟩
  have he := integral_mono_ae hi' hi hpa
  have hscale : 0 ≤ (volume W).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hcomp := mul_le_mul_of_nonneg_left he hscale
  rw [integral_add ((hg.mono_set hWZ).const_mul _) (integrable_const _), integral_const_mul,
    integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hcomp
  have hWpos : 0 < (volume W).toReal := by rw [hWV, ENNReal.toReal_ofReal hv.le]; exact hv
  have h0 := hmono W hWZ hWV
  change _ ≤ 4 * (3 : ℝ) ^ d * a
  refine hcomp.trans ?_
  rw [mul_add, ← mul_left_comm 2]
  rw [show (volume W).toReal⁻¹ * ((volume W).toReal * (2 * (3 ^ d * a))) =
      2 * (3 ^ d * a) by rw [← mul_assoc, inv_mul_cancel₀ hWpos.ne', one_mul]]
  change 2 * volumeAverage W g + 2 * ((3 : ℝ) ^ d * a) ≤ _
  linarith only [h0]

end SpontaneousStochasticity.Omit
