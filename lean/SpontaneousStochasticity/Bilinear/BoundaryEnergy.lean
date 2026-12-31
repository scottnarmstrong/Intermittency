module

public import SpontaneousStochasticity.Bilinear.BoundaryCover
public import SpontaneousStochasticity.Bilinear.LocalEnergy
import SpontaneousStochasticity.Bilinear.BoundaryIntegral

/-! # Summing the normalized energy bounds on the boundary tiles -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Set
open scoped ENNReal

/-- Sum the two normalized gradient bounds at boundary scale. The
coefficient before the product is the number of face tiles times the
volume of a tile. This is the deterministic sum in sections/06-rate.tex:367. -/
theorem bilinear_boundary_energy_le (d N : ℕ) [NeZero N] {s w ν A B : ℝ}
    (hs : 0 < s) (hw : w < s) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    {u v : Vec (d + 1) → Vec (d + 1)} {χ : Vec (d + 1) → ℝ} (hχ : Measurable χ) :
    let R := (N : ℝ) * s
    let Q := openCube (0 : Vec (d + 1)) R
    let H := Q \ openCube 0 (R - 2 * w)
    let normGrad := fun (f : Vec (d + 1) → Vec (d + 1)) (W : Set (Vec (d + 1))) =>
      Real.sqrt ν * normalizedL2On W (fun x => Real.sqrt (vecNormSq (f x)))
    MemLp (HilbertVec.ofVec ∘ u) 2 (volume.restrict Q) →
    MemLp (HilbertVec.ofVec ∘ v) 2 (volume.restrict Q) →
    (∀ x ∈ H, 0 ≤ χ x ∧ χ x ≤ 1) →
    (∀ y ∈ Q, normGrad u (Classical.truncatedOpenCube 0 y R s) ≤ A) →
    (∀ y ∈ Q, normGrad v (Classical.truncatedOpenCube 0 y R s) ≤ B) →
      |∫ x in H, χ x * (ν * vecDot (u x) (v x))| ≤
        2 * (d + 1 : ℝ) * R ^ d * s * A * B := by
  intro R Q H normGrad hu hv hχH huB hvB
  let μ := volume.restrict Q
  let I := Fin (d + 1) × Bool × (Fin d → Fin N)
  let p (x : Vec (d + 1)) := ν * vecDot (u x) (v x)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR : 0 < R := mul_pos hN hs
  have hsR : s ≤ R := by
    change s ≤ (N : ℝ) * s
    exact le_mul_of_one_le_left hs.le (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hvolQ : 0 < (volume Q).toReal := by
    change 0 < (volume (openCube 0 R)).toReal
    rw [Classical.volume_openCube_side _ hR, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    exact pow_pos hR _
  have hp := (bilinear_local_cauchy_schwarz Q hν hvolQ hu hv).1
  obtain ⟨y, hy, hcover⟩ := bilinear_boundary_cover d N hs hw
  let T (i : I) := Classical.truncatedOpenCube 0 (y i) R s
  have hQm : MeasurableSet Q := by
    change MeasurableSet (openCube 0 R)
    rw [Classical.openCube_eq_supBall _ hR]
    exact Metric.isOpen_ball.measurableSet
  have hHm : MeasurableSet H := hQm.diff
    (MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo)
  have hTm (i : I) : MeasurableSet (T i) := by
    change MeasurableSet (openCube (y i) s ∩ Q)
    rw [Classical.openCube_eq_supBall _ hs]
    exact Metric.isOpen_ball.measurableSet.inter hQm
  have hTsub (i : I) : T i ⊆ Q := inter_subset_right
  have hcov : ∀ᵐ x ∂μ, x ∈ H → ∃ i, x ∈ T i :=
    (ae_restrict_of_ae hcover).mono fun _ h hx => by
      obtain ⟨i, hi⟩ := h hx
      exact ⟨i, hi, hx.1⟩
  have hI := bilinear_boundary_integral_le (μ := μ) hHm hTm hcov hp hχ
    (fun x hx => (hχH x hx).1) (fun x hx => (hχH x hx).2)
  have hRst {E : Set (Vec (d + 1))} (hm : MeasurableSet E) (he : E ⊆ Q) :
      μ.restrict E = volume.restrict E := by
    rw [Measure.restrict_restrict hm, inter_eq_left.mpr he]
  have hloc (i : I) : (∫ x in T i, |p x| ∂μ) ≤ s ^ (d + 1) * A * B := by
    rw [hRst (hTm i) (hTsub i)]
    obtain ⟨hlo, hhi⟩ := Classical.truncatedOpenCube_volume_bounds hs hsR (subset_closure (hy i))
    have hpos : 0 < (volume (T i)).toReal := by
      refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ hlo))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi)
      exact ENNReal.ofReal_pos.mpr (pow_pos (half_pos hs) _)
    have hsize := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rw [ENNReal.toReal_ofReal (pow_nonneg hs.le _)] at hsize
    have hrest := Measure.restrict_mono (hTsub i) (le_refl volume)
    have h := (bilinear_local_cauchy_schwarz (T i) hν hpos
      (hu.mono_measure hrest) (hv.mono_measure hrest)).2
    have hnu (f : Vec (d + 1) → Vec (d + 1)) : 0 ≤ normGrad f (T i) :=
      mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
    refine h.trans ?_
    exact mul_le_mul
      (mul_le_mul hsize (huB (y i) (hy i)) (hnu u) (pow_nonneg hs.le _))
      (hvB (y i) (hy i)) (hnu v) (mul_nonneg (pow_nonneg hs.le _) hA)
  rw [hRst hHm sdiff_subset] at hI
  refine hI.trans ((Finset.sum_le_sum fun i _ => hloc i).trans_eq ?_)
  have hcard : Fintype.card I = (d + 1) * (2 * N ^ d) := by
    simp [I]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  push_cast
  dsimp only [R]
  rw [mul_pow, pow_succ]
  ring

end SpontaneousStochasticity.Bilinear
