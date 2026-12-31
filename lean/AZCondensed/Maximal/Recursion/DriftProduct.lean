module

public import AZCondensed.Frozen.Defs.holderHalfSeminorm
public import Homogenization.CoarseGraining.Definitions
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The Hölder estimate for a centered scalar times a Lipschitz field -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- The Hölder seminorm only depends on the almost-everywhere class. -/
theorem restriction_holderHalfSeminorm_congr {Q : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict Q] g) : holderHalfSeminorm Q f = holderHalfSeminorm Q g := by
  unfold holderHalfSeminorm
  apply iInf_congr
  intro u
  apply le_antisymm
  · exact le_iInf fun hu ↦ iInf_le _ (hu.trans h.symm)
  · exact le_iInf fun hu ↦ iInf_le _ (hu.trans h)

/-- The product estimate used in the proof of Lemma 6.2, with cube length replaced by an upper bound
on the diameter in the maximum norm. -/
theorem holderHalfSeminorm_centered_smul_le {V : Set (Vec d)}
    (hV : MeasurableSet V) (hV₀ : volume V ≠ 0) (hVf : volume V ≠ ∞)
    {r K A B : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {u : Vec d → ℝ} {b : Vec d → Vec d} (hu : Integrable u (volume.restrict V))
    (hdiam : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ r)
    (huH : ∀ x ∈ V, ∀ y ∈ V, |u x - u y| ≤ K * ‖x - y‖ ^ (1 / 2 : ℝ))
    (hb : ∀ x ∈ V, ‖b x‖ ≤ A)
    (hbL : ∀ x ∈ V, ∀ y ∈ V, ‖b x - b y‖ ≤ B * ‖x - y‖) :
    holderHalfSeminorm V (fun x ↦ (u x - volumeAverage V u) • b x) ≤
      ENNReal.ofReal (Real.sqrt d * K * (A + r * B)) := by
  let μ := volume.restrict V
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hVf
  have hv : 0 < (volume V).toReal := ENNReal.toReal_pos hV₀ hVf
  let v := fun x ↦ u x - volumeAverage V u
  have hm (x : Vec d) (hx : x ∈ V) : |v x| ≤ K * Real.sqrt r := by
    have hpt : ∀ᵐ y ∂μ, ‖u x - u y‖ ≤ K * Real.sqrt r :=
      (ae_restrict_mem hV).mono fun y hy ↦ by
        rw [Real.norm_eq_abs, Real.sqrt_eq_rpow]
        exact (huH x hx y hy).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hdiam x hx y hy) (by norm_num)) hK)
    have h := norm_integral_le_of_norm_le_const hpt
    have he : (∫ y, u x - u y ∂μ) = (volume V).toReal * v x := by
      rw [integral_sub (integrable_const _) hu, integral_const, smul_eq_mul]
      change (volume.restrict V).real Set.univ * u x - ∫ y, u y ∂μ = _
      rw [Measure.real, Measure.restrict_apply_univ]
      dsimp only [v, volumeAverage]
      calc
        _ = (volume V).toReal * u x - 1 * ∫ y, u y ∂μ := by rw [one_mul]
        _ = _ := by rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hv.ne']
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hv, Measure.real] at h
    change (volume V).toReal * |v x| ≤ _ at h
    rw [show μ Set.univ = volume V from Measure.restrict_apply_univ V, mul_comm _ (volume V).toReal] at h
    exact le_of_mul_le_mul_left h hv
  unfold holderHalfSeminorm
  refine (iInf_le _ (fun x ↦ v x • b x)).trans ((iInf_le _ Filter.EventuallyEq.rfl).trans ?_)
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun hxy ↦ ?_
  apply ENNReal.ofReal_le_ofReal
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have heuc : 0 < vecNorm (x - y) := hnorm.trans_le (ShellField.norm_vec_le_vecNorm _)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos heuc _)]
  have hs : Real.sqrt ‖x - y‖ ≤ Real.sqrt r := Real.sqrt_le_sqrt (hdiam x hx y hy)
  have hH : |v x - v y| ≤ K * Real.sqrt ‖x - y‖ := by
    simpa only [v, sub_sub_sub_cancel_right, Real.sqrt_eq_rpow] using huH x hx y hy
  have hprod :
      ‖v x • b x - v y • b y‖ ≤ K * (A + r * B) * Real.sqrt ‖x - y‖ := by
    rw [show v x • b x - v y • b y =
      (v x - v y) • b x + v y • (b x - b y) by module]
    calc
      _ ≤ ‖(v x - v y) • b x‖ + ‖v y • (b x - b y)‖ := norm_add_le ..
      _ ≤ (K * Real.sqrt ‖x - y‖) * A + (K * Real.sqrt r) * (B * ‖x - y‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul hH (hb x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hm y hy) (hbL x hx y hy) (norm_nonneg _) (by positivity))
      _ ≤ K * (A + r * B) * Real.sqrt ‖x - y‖ := by
        have hbil : K * Real.sqrt r * (B * ‖x - y‖) ≤ K * (r * B) * Real.sqrt ‖x - y‖ := by
          calc
            _ = (K * B * Real.sqrt ‖x - y‖) * (Real.sqrt r * Real.sqrt ‖x - y‖) := by
              rw [show (K * B * Real.sqrt ‖x - y‖) * (Real.sqrt r * Real.sqrt ‖x - y‖) =
                K * Real.sqrt r * (B * (Real.sqrt ‖x - y‖ * Real.sqrt ‖x - y‖)) by ring,
                Real.mul_self_sqrt (norm_nonneg _)]
            _ ≤ (K * B * Real.sqrt ‖x - y‖) * (Real.sqrt r * Real.sqrt r) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (by positivity)
            _ = _ := by rw [Real.mul_self_sqrt hr]; ring
        linarith only [hbil]
  calc
    _ ≤ Real.sqrt d * ‖v x • b x - v y • b y‖ :=
      Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _
    _ ≤ Real.sqrt d * (K * (A + r * B) * Real.sqrt ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
    _ = (Real.sqrt d * K * (A + r * B)) * Real.sqrt ‖x - y‖ := by ring
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (ShellField.norm_vec_le_vecNorm _)) (by positivity)

end AZCondensed.Maximal
