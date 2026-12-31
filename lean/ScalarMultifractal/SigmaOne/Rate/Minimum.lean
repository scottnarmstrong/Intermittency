module

public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The rate function `J` of the largest singular value (Lemma 9.3(a))

Source: `sections/09-thin.tex:36-42`. The cone minimization defining `J = sigmaOneRate`: the
minimum over `{∑ z_i = 0, 2 max z_i − 1 = x}` is a minimum over the dilate by `(1 + x)/2` of one
compact section, which gives attainment and continuity; the segment to `ℓ = qrDrift` gives
monotonicity on each side of `x_*`; completing the square gives `J = J_e` to the right of `x_*`. -/

public section

namespace ScalarMultifractal.SigmaOne.Rate

variable {d : ℕ}

/-- `k = d/((d − 1)(d + 2)) > 0` for `d ≥ 2`. -/
theorem rateVar_pos (hd : 2 ≤ d) : 0 < (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- `∑_i ℓ_i = 0`. -/
theorem sum_qrDrift (hd : 2 ≤ d) : ∑ i, qrDrift d hd i = 0 := by
  have gauss : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ∑ i : Fin d, ((i : ℕ) : ℝ) = d * (d - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)), gauss]
  simp only [qrDrift]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `ℓ_i = ℓ_1 − (i − 1)k`; the index `i : Fin d` is `i + 1` of the source. -/
theorem qrDrift_eq [NeZero d] (hd : 2 ≤ d) (i : Fin d) :
    qrDrift d hd i = qrDrift d hd 0 - (i : ℕ) * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) := by
  simp only [qrDrift, Fin.val_zero, Nat.cast_zero]
  ring

/-- `2ℓ_1 − 1 = x_*`. -/
theorem two_mul_qrDrift_zero [NeZero d] (hd : 2 ≤ d) :
    2 * qrDrift d hd 0 - 1 = -(2 / ((d : ℝ) + 2)) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) + 2 ≠ 0 := by linarith
  simp only [qrDrift, Fin.val_zero, Nat.cast_zero]
  field_simp
  ring

/-- `max_i ℓ_i = ℓ_1`. -/
theorem sup_qrDrift [NeZero d] (hd : 2 ≤ d) :
    Finset.univ.sup' Finset.univ_nonempty (qrDrift d hd) = qrDrift d hd 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.le_sup' _ (Finset.mem_univ _))
  rw [qrDrift_eq hd i]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (rateVar_pos hd).le)

/-- `max_i z_i ≥ 0` on the trace-zero hyperplane. -/
theorem sup_nonneg_of_sum_eq_zero [NeZero d] {z : Fin d → ℝ} (hz : ∑ i, z i = 0) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty z := by
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ ↦ (0 : ℝ)) (g := z)
    Finset.univ_nonempty (by simp [hz])
  exact hi.trans (Finset.le_sup' z (Finset.mem_univ i))

/-- `J` is at most the cost of any feasible point. -/
theorem sigmaOneRate_le [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x) {z : Fin d → ℝ}
    (hz : ∑ i, z i = 0) (hzx : 2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x) :
    sigmaOneRate hd x hx ≤
      (∑ i, (z i - qrDrift d hd i) ^ 2) / (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))) := by
  have hk := rateVar_pos hd
  refine ciInf_le (f := fun z : {z : Fin d → ℝ // ∑ i, z i = 0 ∧
    2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x} ↦ (∑ i, (z.1 i - qrDrift d hd i) ^ 2) /
      (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))))) ⟨0, ?_⟩ ⟨z, hz, hzx⟩
  rintro _ ⟨w, rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (by linarith)

private theorem continuous_sup [NeZero d] :
    Continuous fun z : Fin d → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z :=
  Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i

private theorem sup_smul [NeZero d] {s : ℝ} (hs : 0 ≤ s) (z : Fin d → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (s • z) =
      s * Finset.univ.sup' Finset.univ_nonempty z := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin d)) z
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ j)) hs
  · rw [hi]
    exact Finset.le_sup' (s • z) (Finset.mem_univ i)

/-- The section `Σ = {∑ z_i = 0, max z_i = 1}` of the cone is compact. -/
private theorem isCompact_section [NeZero d] :
    IsCompact {z : Fin d → ℝ | ∑ i, z i = 0 ∧ Finset.univ.sup' Finset.univ_nonempty z = 1} := by
  refine (isCompact_univ_pi fun _ : Fin d ↦
    isCompact_Icc (a := -(d : ℝ)) (b := 1)).of_isClosed_subset
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_sup continuous_const)) ?_
  rintro z ⟨h0, h1⟩ i -
  have hle : ∀ j, z j ≤ 1 := fun j ↦ h1 ▸ Finset.le_sup' z (Finset.mem_univ j)
  refine ⟨?_, hle i⟩
  have h2 : ∑ j ∈ Finset.univ.erase i, z j ≤ ∑ j ∈ Finset.univ.erase i, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ hle j
  have h3 : ∑ j ∈ Finset.univ.erase i, (1 : ℝ) ≤ ∑ _j : Fin d, (1 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ zero_le_one
  have h4 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2 h3
  linarith

/-- For `r ≥ −k(d − 1)/d` some point of trace zero has maximum `ℓ_1 + r` and cost
`r² d/(2k(d − 1)) = (d + 2)r²/2`. The proof takes `z_1 = ℓ_1 + r` and `z_p = ℓ_p − r/(d − 1)`. -/
theorem shifted_drift [NeZero d] (hd : 2 ≤ d) (r : ℝ)
    (hr : -(((d : ℝ) - 1) / d * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))) ≤ r) :
    ∃ z : Fin d → ℝ, ∑ i, z i = 0 ∧
      Finset.univ.sup' Finset.univ_nonempty z = qrDrift d hd 0 + r ∧
      (∑ i, (z i - qrDrift d hd i) ^ 2) / (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))) =
        ((d : ℝ) + 2) / 2 * r ^ 2 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk := rateVar_pos hd
  have hcard : ((Finset.univ.erase (0 : Fin d)).card : ℝ) = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  let y : Fin d → ℝ := fun i ↦ if i = 0 then r else -(r / (d - 1))
  have hy0 : y 0 = r := ite_eq_left rfl
  have hy : ∀ i ∈ Finset.univ.erase (0 : Fin d), y i = -(r / (d - 1)) :=
    fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
  have hys : ∑ i, y i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), Finset.sum_congr rfl hy,
      Finset.sum_const, nsmul_eq_mul, hcard, hy0]
    field_simp
    ring
  have hyq : ∑ i, y i ^ 2 = d / (d - 1) * r ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
      Finset.sum_congr rfl fun i hi ↦ by rw [hy i hi], Finset.sum_const, nsmul_eq_mul, hcard, hy0]
    field_simp
    ring
  refine ⟨fun i ↦ qrDrift d hd i + y i, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, sum_qrDrift, hys, add_zero]
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · by_cases hi : i = 0
      · rw [hi, hy0]
      · rw [hy i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩), qrDrift_eq hd i]
        have hi1 : (1 : ℝ) ≤ (i : ℕ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ hi (Fin.ext (by simpa using h))
        have h2 := mul_le_mul_of_nonneg_right hi1 hk.le
        have h3 : -((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) ≤ r + r / (d - 1) := by
          have h4 := mul_le_mul_of_nonneg_left hr (div_pos h0 h1).le
          have h5 : (d : ℝ) / (d - 1) * r = r + r / (d - 1) := by field_simp; ring
          rw [h5] at h4
          refine le_trans (le_of_eq ?_) h4
          field_simp
        linarith
    · conv_lhs => rw [← hy0]
      exact Finset.le_sup' (fun i ↦ qrDrift d hd i + y i) (Finset.mem_univ 0)
  · simp only [add_sub_cancel_left, hyq]
    field_simp

/-- Completing the square: for weights `w` of sum one and every `q`, the linear form
`2q ∑ w_i z_i` minus the cost of `z` is at most its value at `ℓ` plus `2kq²(∑ w_i² − 1/d)`. -/
theorem linear_sub_cost_le (hd : 2 ≤ d) {z w : Fin d → ℝ} (hz : ∑ i, z i = 0)
    (hw : ∑ i, w i = 1) (q : ℝ) :
    2 * q * ∑ i, w i * z i -
        (∑ i, (z i - qrDrift d hd i) ^ 2) / (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))) ≤
      2 * q * ∑ i, w i * qrDrift d hd i +
        2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) * q ^ 2 * (∑ i, w i ^ 2 - 1 / d) := by
  have hk := rateVar_pos hd
  have hl := sum_qrDrift hd
  have h0 : (d : ℝ) ≠ 0 := by positivity
  generalize (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) = k at hk ⊢
  generalize qrDrift d hd = l at hl ⊢
  have key : 0 ≤ ∑ i, (z i - l i - 2 * k * q * (w i - 1 / d)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have e : ∑ i, (z i - l i - 2 * k * q * (w i - 1 / d)) ^ 2 =
      ∑ i, (z i - l i) ^ 2 - 4 * k * q * (∑ i, w i * z i - ∑ i, w i * l i) +
        4 * k ^ 2 * q ^ 2 * (∑ i, w i ^ 2 - 1 / d) := by
    have e1 : ∀ i, (z i - l i - 2 * k * q * (w i - 1 / d)) ^ 2 =
        (z i - l i) ^ 2 - 4 * k * q * (w i * z i - w i * l i) + 4 * k * q / d * (z i - l i) +
          4 * k ^ 2 * q ^ 2 * (w i ^ 2 - 2 / d * w i + 1 / d ^ 2) := fun i ↦ by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, hl, hw,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [e] at key
  rw [← sub_nonneg]
  have e2 : 2 * q * ∑ i, w i * l i + 2 * k * q ^ 2 * (∑ i, w i ^ 2 - 1 / d) -
      (2 * q * ∑ i, w i * z i - (∑ i, (z i - l i) ^ 2) / (2 * k)) =
      (∑ i, (z i - l i) ^ 2 - 4 * k * q * (∑ i, w i * z i - ∑ i, w i * l i) +
        4 * k ^ 2 * q ^ 2 * (∑ i, w i ^ 2 - 1 / d)) / (2 * k) := by
    field_simp
    ring
  rw [e2]
  exact div_nonneg key (by linarith)

/-- The section is not empty. -/
private theorem section_nonempty [NeZero d] (hd : 2 ≤ d) :
    {z : Fin d → ℝ | ∑ i, z i = 0 ∧ Finset.univ.sup' Finset.univ_nonempty z = 1}.Nonempty := by
  have h4 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨z, h0, h1, -⟩ := shifted_drift hd (1 - qrDrift d hd 0) (by
    have h2 := two_mul_qrDrift_zero hd
    have h5 : 0 < 2 / ((d : ℝ) + 2) := by positivity
    have h6 : 0 ≤ ((d : ℝ) - 1) / d * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (rateVar_pos hd).le
    linarith)
  exact ⟨z, h0, by rw [h1]; ring⟩

/-- The feasible values at `x` are the values on the dilate `((1 + x)/2)Σ` of the section. -/
private theorem range_feasible_eq [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x)
    (f : (Fin d → ℝ) → ℝ) :
    Set.range (fun z : {z : Fin d → ℝ // ∑ i, z i = 0 ∧
        2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x} ↦ f z.1) =
      (fun z ↦ f (((1 + x) / 2) • z)) ''
        {z : Fin d → ℝ | ∑ i, z i = 0 ∧ Finset.univ.sup' Finset.univ_nonempty z = 1} := by
  have hs : 0 ≤ (1 + x) / 2 := by linarith
  ext c
  constructor
  · rintro ⟨⟨z, h0, h1⟩, rfl⟩
    have hm : Finset.univ.sup' Finset.univ_nonempty z = (1 + x) / 2 := by linarith
    rcases hs.eq_or_lt with h | h
    · obtain ⟨σ, hσ⟩ := section_nonempty hd
      refine ⟨σ, hσ, ?_⟩
      have hz : z = 0 := by
        have hle : ∀ i ∈ Finset.univ, z i ≤ 0 := fun i hi ↦
          (Finset.le_sup' z hi).trans (by rw [hm, ← h])
        exact funext fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos hle).1 h0 i (Finset.mem_univ i)
      simp only [← h, zero_smul, hz]
    · refine ⟨((1 + x) / 2)⁻¹ • z, ⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]
      · rw [sup_smul (inv_nonneg.2 hs), hm, inv_mul_cancel₀ h.ne']
      · simp only [smul_inv_smul₀ h.ne']
  · rintro ⟨z, ⟨h0, h1⟩, rfl⟩
    refine ⟨⟨((1 + x) / 2) • z, ?_, ?_⟩, rfl⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]
    · rw [sup_smul hs, h1]
      ring

private theorem sigmaOneRate_eq_sInf [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x) :
    sigmaOneRate hd x hx =
      sInf ((fun z : Fin d → ℝ ↦ (∑ i, ((((1 + x) / 2) • z) i - qrDrift d hd i) ^ 2) /
          (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))))) ''
        {z : Fin d → ℝ | ∑ i, z i = 0 ∧ Finset.univ.sup' Finset.univ_nonempty z = 1}) :=
  congrArg sInf (range_feasible_eq hd hx fun z ↦ (∑ i, (z i - qrDrift d hd i) ^ 2) /
    (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))))

/-- `J` is finite: the minimum defining it is attained. -/
theorem exists_sigmaOneRate_eq [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x) :
    ∃ z : Fin d → ℝ, ∑ i, z i = 0 ∧ 2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x ∧
      sigmaOneRate hd x hx =
        (∑ i, (z i - qrDrift d hd i) ^ 2) / (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))) := by
  obtain ⟨z, ⟨h0, h1⟩, hz⟩ := isCompact_section.exists_sInf_image_eq (section_nonempty hd)
    (f := fun z : Fin d → ℝ ↦ (∑ i, ((((1 + x) / 2) • z) i - qrDrift d hd i) ^ 2) /
      (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))))
    (Continuous.continuousOn (by simp only [Pi.smul_apply]; fun_prop))
  refine ⟨((1 + x) / 2) • z, ?_, ?_, (sigmaOneRate_eq_sInf hd hx).trans hz⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, mul_zero]
  · rw [sup_smul (by linarith), h1]
    ring

/-- `J` is continuous on `[−1, ∞)`. -/
theorem continuous_sigmaOneRate [NeZero d] (hd : 2 ≤ d) :
    Continuous fun x : Set.Ici (-1 : ℝ) ↦ sigmaOneRate hd x.1 x.2 := by
  refine Continuous.congr ((isCompact_section (d := d)).continuous_sInf
    (f := fun (x : Set.Ici (-1 : ℝ)) (z : Fin d → ℝ) ↦
      (∑ i, ((((1 + x.1) / 2) • z) i - qrDrift d hd i) ^ 2) /
        (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))))) ?_) fun x ↦ (sigmaOneRate_eq_sInf hd x.2).symm
  simp only [Function.HasUncurry.uncurry, id, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- `J` decreases towards `x_*`: if `y'` lies between `y` and `x_*`, then `J(y') ≤ J(y)`. -/
theorem sigmaOneRate_le_of_mem_uIcc [NeZero d] (hd : 2 ≤ d) {y y' : ℝ} (hy : -1 ≤ y)
    (hy' : -1 ≤ y') (h : y' ∈ Set.uIcc y (-(2 / ((d : ℝ) + 2)))) :
    sigmaOneRate hd y' hy' ≤ sigmaOneRate hd y hy := by
  obtain ⟨z, h0, h1, hz⟩ := exists_sigmaOneRate_eq hd hy
  let p : ℝ → Fin d → ℝ := fun s i ↦ z i + s * (qrDrift d hd i - z i)
  have hp : Continuous fun s ↦ 2 * Finset.univ.sup' Finset.univ_nonempty (p s) - 1 :=
    (continuous_const.mul (continuous_sup.comp (by fun_prop))).sub continuous_const
  have hp0 : p 0 = z := by funext i; simp [p]
  have hp1 : p 1 = qrDrift d hd := by funext i; simp [p]
  have hivt := intermediate_value_uIcc (a := 0) (b := 1) hp.continuousOn
  simp only [hp0, hp1, h1, sup_qrDrift hd, two_mul_qrDrift_zero hd] at hivt
  obtain ⟨s, hs, hsy⟩ := hivt h
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hs0 : ∑ i, p s i = 0 := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h0,
      sum_qrDrift hd, sub_zero, mul_zero, add_zero]
  refine (sigmaOneRate_le hd hy' hs0 hsy).trans ?_
  rw [hz]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
    (mul_pos two_pos (rateVar_pos hd)).le
  have e : p s i - qrDrift d hd i = (1 - s) * (z i - qrDrift d hd i) := by simp only [p]; ring
  rw [e, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1]))

/-- `J = J_e` on `[x_*, ∞)`. -/
theorem sigmaOneRate_eq_quadratic [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x)
    (h : -(2 / ((d : ℝ) + 2)) ≤ x) :
    sigmaOneRate hd x hx = ((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2 := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hk := rateVar_pos hd
  have hl := two_mul_qrDrift_zero hd
  refine le_antisymm ?_ ?_
  · obtain ⟨z, h0, h1, hz⟩ := shifted_drift hd ((x - -(2 / ((d : ℝ) + 2))) / 2) (by
      have h6 : 0 ≤ ((d : ℝ) - 1) / d * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) hk.le
      linarith)
    refine (sigmaOneRate_le hd hx h0 (by rw [h1]; linarith)).trans (le_of_eq ?_)
    rw [hz]
    ring
  · obtain ⟨z, h0, h1, hz⟩ := exists_sigmaOneRate_eq hd hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin d)) z
    have hli : qrDrift d hd i ≤ qrDrift d hd 0 := by
      rw [← sup_qrDrift hd]
      exact Finset.le_sup' _ (Finset.mem_univ i)
    have hq : 0 ≤ ((d : ℝ) + 2) / 4 * (x - -(2 / ((d : ℝ) + 2))) :=
      mul_nonneg (by linarith) (by linarith)
    have key := linear_sub_cost_le hd (w := Pi.single i 1) h0 (by simp)
      (((d : ℝ) + 2) / 4 * (x - -(2 / ((d : ℝ) + 2))))
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, ite_pow, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← hz] at key
    have h4 := mul_le_mul_of_nonneg_left hli hq
    have h5 : (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * (1 - 1 / d) = 1 / (d + 2) := by field_simp
    have hzi : z i = (1 + x) / 2 := by rw [hi] at h1; linarith
    have hl0 : qrDrift d hd 0 = (1 + -(2 / ((d : ℝ) + 2))) / 2 := by linarith
    rw [hzi] at key
    rw [hl0] at h4
    have h6 : 2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) *
        (((d : ℝ) + 2) / 4 * (x - -(2 / ((d : ℝ) + 2)))) ^ 2 * (1 - 1 / d) =
        ((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2 := by
      calc _ = 2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * (1 - 1 / d)) *
          (((d : ℝ) + 2) / 4 * (x - -(2 / ((d : ℝ) + 2)))) ^ 2 := by ring
        _ = _ := by rw [h5]; field_simp; ring
    rw [h6] at key
    linarith

end ScalarMultifractal.SigmaOne.Rate
