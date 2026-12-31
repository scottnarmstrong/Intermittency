module

public import SpontaneousStochasticity.Classical.CubeGeometry
public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Lattice

/-! # Supremum interpolation on a triadic cube -/

public section

open Homogenization MeasureTheory Set Real
open scoped ENNReal

namespace SpontaneousStochasticity.Classical

private theorem interpolation_max_abs {d : ℕ} {y : Vec d} {r : ℝ} (hr : 0 < r)
    {w : Vec d → ℝ} (hw : ContinuousOn w (closure (openCube y r))) :
    ∃ x ∈ closure (openCube y r),
      |w x| = (eLpNormEssSup w (volume.restrict (openCube y r))).toReal ∧
        ∀ z ∈ closure (openCube y r), |w z| ≤ |w x| := by
  let Q := openCube y r
  have ho : IsOpen Q := by
    change IsOpen (openCube y r)
    rw [openCube_eq_supBall y hr]
    exact Metric.isOpen_ball
  have hK : IsCompact (closure Q) := by
    change IsCompact (closure (openCube y r))
    rw [closure_openCube_eq_supClosedBall y hr]
    exact isCompact_closedBall _ _
  have hy : y ∈ Q := by
    change y ∈ openCube y r
    rw [openCube_eq_supBall y hr]
    exact Metric.mem_ball_self (half_pos hr)
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn ⟨y, subset_closure hy⟩ hw.abs
  have hmax {z : Vec d} (hz : z ∈ closure Q) : |w z| ≤ |w x| := hm hz
  let W := (eLpNormEssSup w (volume.restrict Q)).toReal
  have hupperE : eLpNormEssSup w (volume.restrict Q) ≤ ENNReal.ofReal |w x| := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using hmax (subset_closure hz)
  have hlt := hupperE.trans_lt ENNReal.ofReal_lt_top
  have hupper : W ≤ |w x| :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hupperE).trans_eq
      (ENNReal.toReal_ofReal (abs_nonneg _))
  have hae : (fun z ↦ min |w z| W) =ᵐ[volume.restrict Q] fun z ↦ |w z| := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict Q)] with z hz
    apply min_eq_left
    have hh := ENNReal.toReal_mono hlt.ne hz
    simpa only [W, ← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hh
  have heq : EqOn (fun z ↦ min |w z| W) (fun z ↦ |w z|) Q :=
    Measure.eqOn_open_of_ae_eq hae ho ((hw.abs.inf' continuousOn_const).mono subset_closure)
      (hw.abs.mono subset_closure)
  have hxW := heq.of_subset_closure (hw.abs.inf' continuousOn_const) hw.abs
    subset_closure (Subset.rfl : closure Q ⊆ closure Q) hx
  exact ⟨x, hx, le_antisymm (min_eq_left_iff.mp hxW) hupper, fun _ hz ↦ hmax hz⟩

private theorem interpolation_power_balance {D B p α W H A : ℝ}
    (hD : 0 ≤ D) (hB : 1 ≤ B) (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1)
    (hW : 0 < W) (hH : 0 < H) (hA : 0 ≤ A)
    (hmass : ((W / 2 / H) ^ α⁻¹ / B) ^ D * (W / 2) ^ p ≤ A) :
    W ≤ 2 * B * (A ^ p⁻¹) ^ (p * α / (D + p * α)) *
      H ^ (1 - p * α / (D + p * α)) := by
  let b := D / α
  let q := (p + b)⁻¹
  let θ := p * α / (D + p * α)
  let U := W / 2
  have hb : 0 ≤ b := div_nonneg hD hα.le
  have hpb : 0 < p + b := by linarith
  have hq : 0 < q := inv_pos.mpr hpb
  have hθ : θ = p * q := by
    dsimp [θ, q, b]
    have hn : D + p * α ≠ 0 := by positivity
    field_simp
    ring
  have hu : 0 < U := half_pos hW
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hmass' : U ^ (p + b) ≤ A * (B ^ D * H ^ b) := by
    have he : α⁻¹ * D = b := by dsimp [b]; rw [div_eq_mul_inv, mul_comm]
    rw [div_rpow (rpow_nonneg (div_nonneg hu.le hH.le) _) hB'.le,
      ← rpow_mul (div_nonneg hu.le hH.le), he, div_rpow hu.le hH.le] at hmass
    rw [rpow_add hu, mul_comm (U ^ p)]
    have hden : 0 < B ^ D * H ^ b := mul_pos (rpow_pos_of_pos hB' _) (rpow_pos_of_pos hH _)
    apply (div_le_iff₀ hden).mp
    change (U ^ b / H ^ b / B ^ D) * U ^ p ≤ A at hmass
    convert hmass using 1
    field_simp
  have hpow := rpow_le_rpow (rpow_nonneg hu.le _) hmass' hq.le
  have hsum : (p + b) * q = 1 := mul_inv_cancel₀ hpb.ne'
  rw [← rpow_mul hu.le, hsum, rpow_one,
    mul_rpow hA (by positivity), mul_rpow (by positivity : 0 ≤ B ^ D)
      (by positivity : 0 ≤ H ^ b), ← rpow_mul hB'.le, ← rpow_mul hH.le] at hpow
  have hDq : D * q ≤ 1 := by
    have hDb : D ≤ b := (le_div_iff₀ hα).2 (by nlinarith only [hα', hD])
    rw [← hsum]
    exact mul_le_mul_of_nonneg_right (by linarith only [hDb, hp]) hq.le
  have hBpow := rpow_le_rpow_of_exponent_le hB hDq
  rw [rpow_one] at hBpow
  have hHexp : b * q = 1 - θ := by
    rw [hθ, ← hsum]
    ring
  have hAexp : p⁻¹ * θ = q := by
    rw [hθ, ← mul_assoc, inv_mul_cancel₀ (by linarith : p ≠ 0), one_mul]
  rw [hHexp] at hpow
  have hlp : A ^ q = (A ^ p⁻¹) ^ θ := by rw [← rpow_mul hA, hAexp]
  rw [hlp] at hpow
  have hle : U ≤ (A ^ p⁻¹) ^ θ * (B * H ^ (1 - θ)) :=
    hpow.trans (by gcongr)
  change W ≤ 2 * B * (A ^ p⁻¹) ^ θ * H ^ (1 - θ)
  calc
    W = 2 * U := by dsimp [U]; ring
    _ ≤ 2 * ((A ^ p⁻¹) ^ θ * (B * H ^ (1 - θ))) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = _ := by ring

/-- The appendix interpolation bound, with the unnormalized integral for the finite
`Lp` norm and the essential supremum for the `L∞` norm. -/
theorem cube_interpolation (d : ℕ) :
    ∃ C : ℝ, ∀ (j : ℤ) (y : Vec d) (p α : ℝ), 1 ≤ p → 0 < α → α ≤ 1 →
      ∀ w : Vec d → ℝ, ContinuousOn w (closure (openCube y (3 ^ j))) →
      ∀ H : ℝ,
      (∀ x ∈ closure (openCube y (3 ^ j)), ∀ z ∈ closure (openCube y (3 ^ j)),
        |w x - w z| ≤ H * euclideanDist x z ^ α) →
      let Q := openCube y (3 ^ j)
      let W := (eLpNormEssSup w (volume.restrict Q)).toReal
      (3 : ℝ) ^ (-α * (j : ℝ)) * W ≤ H →
      let θ := p * α / (d + p * α)
      W ≤ C * ((∫ x in Q, |w x| ^ p) ^ p⁻¹) ^ θ * H ^ (1 - θ) := by
  let B : ℝ := max 1 d
  have hB : 1 ≤ B := le_max_left ..
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨2 * B, ?_⟩
  intro j y p α hp hα hα' w hw H hholder
  dsimp only
  let R : ℝ := 3 ^ j
  let Q := openCube y R
  let W := (eLpNormEssSup w (volume.restrict Q)).toReal
  let θ : ℝ := p * α / (d + p * α)
  intro hH
  change (3 : ℝ) ^ (-α * (j : ℝ)) * W ≤ H at hH
  change W ≤ 2 * B * ((∫ x in Q, |w x| ^ p) ^ p⁻¹) ^ θ * H ^ (1 - θ)
  by_cases hW : W = 0
  · rw [hW]
    exact mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg (rpow_nonneg
      (integral_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _) _) _))
      (rpow_nonneg (by simpa only [hW, mul_zero] using hH) _)
  have hWpos : 0 < W := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hW)
  have hHpos : 0 < H := (mul_pos (rpow_pos_of_pos (by norm_num) _) hWpos).trans_le hH
  have hR : 0 < R := by dsimp [R]; positivity
  have hscale : W ≤ R ^ α * H := by
    have he : (3 : ℝ) ^ (-α * (j : ℝ)) = (R ^ α)⁻¹ := by
      rw [show -α * (j : ℝ) = -((j : ℝ) * α) by ring, rpow_neg (by norm_num),
        rpow_mul (by norm_num : (0 : ℝ) ≤ 3), rpow_intCast]
    rwa [he, ← div_eq_inv_mul, div_le_iff₀ (rpow_pos_of_pos hR _), mul_comm H] at hH
  let r := (W / 2 / H) ^ α⁻¹ / B
  have hrbase : 0 < W / 2 / H := div_pos (half_pos hWpos) hHpos
  have hr : 0 < r := div_pos (rpow_pos_of_pos hrbase _) hBpos
  have hpow : (B * r) ^ α = W / 2 / H := by
    have he : B * r = (W / 2 / H) ^ α⁻¹ := by dsimp [r]; field_simp
    rw [he, rpow_inv_rpow hrbase.le hα.ne']
  have hrR : r ≤ R := by
    have hb : B * r ≤ R := by
      rw [← rpow_le_rpow_iff (mul_nonneg hBpos.le hr.le) hR.le hα, hpow,
        div_le_iff₀ hHpos]
      exact (half_le_self hWpos.le).trans hscale
    exact (le_mul_of_one_le_left hr.le hB).trans hb
  obtain ⟨x, hx, hxW, hmax⟩ := interpolation_max_abs hR hw
  change |w x| = W at hxW
  obtain ⟨z, hzQ, hxz⟩ := exists_openCube_subset_with_mem_closure hr hrR hx
  let D := openCube z r
  have hhalf (v : Vec d) (hv : v ∈ D) : W / 2 ≤ |w v| := by
    have hzv : dist v z < r / 2 := by
      change v ∈ openCube z r at hv
      rwa [openCube_eq_supBall z hr, Metric.mem_ball] at hv
    have hxz' : dist x z ≤ r / 2 := by
      rwa [closure_openCube_eq_supClosedBall z hr, Metric.mem_closedBall] at hxz
    have hdist : dist x v ≤ r := by
      have hh := dist_triangle x z v
      rw [dist_comm z v] at hh
      linarith only [hh, hxz', hzv]
    have hdist' : euclideanDist x v ≤ B * r := by
      calc
        euclideanDist x v = ‖HilbertVec.ofVec (x - v)‖ := euclideanNorm_eq_norm_ofVec _
        _ ≤ (d : ℝ) * ‖x - v‖ := HilbertVec.norm_ofVec_le_mul_norm _
        _ ≤ B * r := by rw [← dist_eq_norm]; gcongr; exact le_max_right ..
    have hc := (hholder x hx v (subset_closure (hzQ hv))).trans
      (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (euclideanDist_nonneg _ _) hdist' hα.le) hHpos.le)
    rw [hpow] at hc
    have hh : H * (W / 2 / H) = W / 2 := by field_simp
    rw [hh] at hc
    have ht := abs_sub_abs_le_abs_sub (w x) (w v)
    rw [hxW] at ht
    linarith only [hc, ht]
  have hQo : IsOpen Q := by
    change IsOpen (openCube y R)
    rw [openCube_eq_supBall y hR]
    exact Metric.isOpen_ball
  have hDo : IsOpen D := by
    change IsOpen (openCube z r)
    rw [openCube_eq_supBall z hr]
    exact Metric.isOpen_ball
  have hQfin : volume Q < ∞ := by
    change volume (openCube y R) < ∞
    rw [volume_openCube_side y hR]
    exact ENNReal.ofReal_lt_top
  have hDfin : volume D < ∞ := (measure_mono hzQ).trans_lt hQfin
  have hi : IntegrableOn (fun v ↦ |w v| ^ p) Q := by
    let : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa only [Measure.restrict_apply_univ] using hQfin⟩
    refine (integrable_const (|w x| ^ p)).mono' ?_ ?_
    · exact ((hw.abs.rpow_const (fun _ _ ↦ Or.inr (by linarith))).mono
        subset_closure).aemeasurable hQo.measurableSet |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) hQo.measurableSet] with v hv
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      exact rpow_le_rpow (abs_nonneg _) (hmax v (subset_closure hv)) (by linarith)
  have hmass : r ^ (d : ℝ) * (W / 2) ^ p ≤ ∫ v in Q, |w v| ^ p := by
    rw [rpow_natCast]
    calc
      _ = ∫ _ in D, (W / 2) ^ p := by
        change _ = ∫ _ in openCube z r, (W / 2) ^ p
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_openCube_side z hr,
          ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
      _ ≤ ∫ v in D, |w v| ^ p := by
        let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa only [Measure.restrict_apply_univ] using hDfin⟩
        apply setIntegral_mono_on (integrable_const _) (hi.mono_set hzQ) hDo.measurableSet
        exact fun v hv ↦ rpow_le_rpow (half_pos hWpos).le (hhalf v hv) (by linarith)
      _ ≤ _ := setIntegral_mono_set hi
        (Filter.Eventually.of_forall fun _ ↦ rpow_nonneg (abs_nonneg _) _)
        hzQ.eventuallySubset
  exact interpolation_power_balance (by positivity : 0 ≤ (d : ℝ)) hB hp hα hα'
    hWpos hHpos (integral_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _) hmass

end SpontaneousStochasticity.Classical
