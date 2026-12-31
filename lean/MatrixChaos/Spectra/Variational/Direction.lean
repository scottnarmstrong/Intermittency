module

public import MatrixChaos.Spectra.Variational.Geometry
public import MatrixChaos.Frozen.Defs.energyExponent
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! # The energy tilt line and the direction-spectrum switch (`12-spectra.tex:194–201`) -/

public section

open Set Matrix
open scoped BigOperators

namespace MatrixChaos.Spectra

variable {d : ℕ} [NeZero d] {hd : 2 ≤ d} {v : ℝ} {hv : 0 < v}

private theorem thetaE_apply (i : Fin d) :
    thetaE d i = (if i = 0 then 2 else 0) - 2 / (d : ℝ) := by
  classical
  simp [thetaE, projSumZero, Pi.single_apply]

theorem smul_thetaE_mem_sumZero (t : ℝ) : t • thetaE d ∈ sumZero d := by
  classical
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  change ∑ i, t * thetaE d i = 0
  simp only [← Finset.mul_sum, thetaE_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd0, sub_self, mul_zero]

theorem thetaE_dotProduct_of_sumZero (z : Fin d → ℝ) (hz : z ∈ sumZero d) :
    thetaE d ⬝ᵥ z = 2 * z 0 := by
  classical
  change ∑ i, z i = 0 at hz
  simp only [dotProduct, thetaE_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hz, mul_zero, sub_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tiltPoint_thetaE_rate (hd : 2 ≤ d) (hv : 0 < v) (t : ℝ) :
    qrRate d hd v hv (tiltPoint d hd v (t • thetaE d) (smul_thetaE_mem_sumZero t)) =
      v / 2 * t ^ 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hθ : thetaE d ∈ sumZero d := by simpa using smul_thetaE_mem_sumZero (d := d) 1
  rw [tiltRate_eq, smul_dotProduct, dotProduct_smul, thetaE_dotProduct_of_sumZero _ hθ, thetaE_apply, ite_eq_left rfl]
  simp only [smul_eq_mul, spectraK]
  field_simp
  ring

theorem tiltPoint_thetaE_level (hd : 2 ≤ d) (v t : ℝ) :
    qrLevel d v (tiltPoint d hd v (t • thetaE d) (smul_thetaE_mem_sumZero t)) =
      d + v / 2 - v * t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  simp only [qrLevel, tiltPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaE_apply,
    ite_true, qrDrift, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, spectraB, spectraK]
  field_simp
  ring

private theorem tiltPoint_thetaE_sub_first (hd : 2 ≤ d) (v t : ℝ)
    {i : Fin d} (hi : i ≠ 0) :
    tiltPoint d hd v (t • thetaE d) (smul_thetaE_mem_sumZero t) i -
      tiltPoint d hd v (t • thetaE d) (smul_thetaE_mem_sumZero t) 0 =
      spectraK d hd v * (-(i.val : ℝ) - 2 * t) := by
  simp only [tiltPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaE_apply, ite_eq_right hi,
    ite_true, qrDrift, Fin.val_zero, Nat.cast_zero]
  ring

theorem tiltPoint_thetaE_mem_qrCone (hd : 2 ≤ d) (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    tiltPoint d hd v (t • thetaE d) (smul_thetaE_mem_sumZero t) ∈ qrCone d := by
  have hk := spectraK_pos hd hv
  have hz : qrDrift d hd v ∈ qrCone d := qrDrift_mem_qrCone hd hv
  have hθ : Antitone (thetaE d) := by
    intro i j hij
    by_cases hj : j = 0
    · have h : i = j := le_antisymm hij (hj ▸ Fin.zero_le _)
      rw [h]
    · rw [thetaE_apply, thetaE_apply, ite_eq_right hj]
      split <;> linarith
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact add_le_add (hz.1 hij) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hθ hij) ht) hk.le)
  · have h₁ : ∑ i, qrDrift d hd v i = 0 := hz.2
    have h₂ : ∑ i, t * thetaE d i = 0 := smul_thetaE_mem_sumZero t
    change ∑ i, (qrDrift d hd v i + spectraK d hd v * (t * thetaE d i)) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
    ring

theorem tiltPoint_thetaE_gap (hd : 2 ≤ d) (hv : 0 < v) (t : ℝ) :
    let z := tiltPoint d hd v (t • thetaE d) (smul_thetaE_mem_sumZero t)
    (⨆ i, z i) - z 0 = spectraK d hd v * max 0 (-1 - 2 * t) := by
  intro z
  have hk := spectraK_pos hd hv
  let j : Fin d := ⟨1, by omega⟩
  have hj : j ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    contradiction
  have hfirst (i : Fin d) : z i - z 0 ≤ spectraK d hd v * max 0 (-1 - 2 * t) := by
    by_cases hi : i = 0
    · rw [hi, sub_self]
      exact mul_nonneg hk.le (le_max_left _ _)
    · rw [tiltPoint_thetaE_sub_first hd v t hi]
      have hi' : (1 : ℝ) ≤ i.val := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => hi (Fin.ext h))
      exact mul_le_mul_of_nonneg_left ((by linarith : -(i.val : ℝ) - 2 * t ≤ -1 - 2 * t).trans
        (le_max_right _ _)) hk.le
  have hb : BddAbove (range z) := (finite_range z).bddAbove
  refine le_antisymm (sub_le_iff_le_add.2 (ciSup_le fun i => sub_le_iff_le_add.1 (hfirst i))) ?_
  rw [mul_max_of_nonneg _ _ hk.le, mul_zero, max_le_iff]
  exact ⟨sub_nonneg.2 (le_ciSup hb 0), by
    have h := sub_le_sub_right (le_ciSup hb j) (z 0)
    rwa [tiltPoint_thetaE_sub_first hd v t hj, show (j.val : ℝ) = 1 by norm_num [j]] at h⟩

omit [NeZero d] in
theorem spectraK_mul_criticalOrder (hd : 2 ≤ d) (hv : 0 < v) :
    2 * spectraK d hd v * Real.sqrt (2 * d / v) =
      d * Real.sqrt (2 * d * v) / (2 * (d - 1)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hvq : v * Real.sqrt (2 * d / v) = Real.sqrt (2 * d * v) := by
    rw [← Real.sqrt_sq hv.le, ← Real.sqrt_mul (sq_nonneg v)]
    congr 1
    rw [Real.sqrt_sq hv.le]
    field_simp
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold spectraK
  rw [← hvq]
  field_simp
  ring

omit [NeZero d] in
theorem criticalOrder_pos_and_sq (hd : 2 ≤ d) (hv : 0 < v) :
    0 < Real.sqrt (2 * d / v) ∧ v / 2 * Real.sqrt (2 * d / v) ^ 2 = d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h : 0 < 2 * (d : ℝ) / v := by positivity
  refine ⟨Real.sqrt_pos.2 h, ?_⟩
  rw [Real.sq_sqrt h.le]
  field_simp

omit [NeZero d] in
theorem directionThreshold_eq_neg_criticalOrder_iff (hd : 2 ≤ d) (hv : 0 < v) :
    max (-Real.sqrt (2 * d / v)) (-(1 + 1 / spectraK d hd v) / 2) =
        -Real.sqrt (2 * d / v) ↔
      spectraK d hd v * (2 * Real.sqrt (2 * d / v) - 1) ≤ 1 := by
  have hk := spectraK_pos hd hv
  rw [max_eq_left_iff]
  calc
    _ ↔ 2 * Real.sqrt (2 * d / v) - 1 ≤ 1 / spectraK d hd v := by
      constructor <;> intro h <;> linarith only [h]
    _ ↔ _ := by rw [le_div_iff₀ hk, mul_comm]

omit [NeZero d] in
theorem exists_small_intensity_direction_switch (hd : 2 ≤ d) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < d * (d + 2) / 2 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ β : ℝ, β ^ 2 = γ →
        spectraK d hd (energyExponent d (1 / 2) β) *
          (2 * Real.sqrt (2 * d / energyExponent d (1 / 2) β) - 1) ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hd2 : (0 : ℝ) < d + 2 := by linarith
  let R : ℝ := 2 * (d - 1) / d
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨min (d * (d + 2) / 4) (R ^ 2 * (d + 2) / (8 * d)),
    lt_min (by positivity) (by positivity), ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith only [mul_pos hd0 hd2])
  intro γ hγ hγ₀ β hβ
  let v := energyExponent d (1 / 2) β
  have hv : v = 4 * γ / (d + 2) := by
    unfold v energyExponent tensorB
    rw [hβ]
    ring
  have hv₀ : 0 < v := by rw [hv]; positivity
  have hbound : 2 * d * v ≤ R ^ 2 := by
    have h := (le_div_iff₀ (show 0 < 8 * (d : ℝ) by positivity)).1
      (hγ₀.trans (min_le_right _ _))
    rw [hv]
    rw [← mul_div_assoc, div_le_iff₀ hd2]
    linarith only [h]
  have hsqrt := Real.sqrt_le_iff.2 ⟨hR.le, hbound⟩
  change spectraK d hd v * (2 * Real.sqrt (2 * d / v) - 1) ≤ 1
  calc
    _ ≤ 2 * spectraK d hd v * Real.sqrt (2 * d / v) := by
      linarith only [(spectraK_pos hd hv₀).le]
    _ = d * Real.sqrt (2 * d * v) / (2 * (d - 1)) := spectraK_mul_criticalOrder hd hv₀
    _ ≤ 1 := by
      rw [div_le_iff₀ (show 0 < 2 * ((d : ℝ) - 1) by positivity), one_mul]
      exact (mul_le_mul_of_nonneg_left hsqrt hd0.le).trans (by dsimp [R]; field_simp; rfl)

end MatrixChaos.Spectra
