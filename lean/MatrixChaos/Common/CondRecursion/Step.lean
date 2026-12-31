module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Taylor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # One step of a recursion with conditional moment bounds

The change of `E‖Z‖^q` under `Z ↦ Z + Δ`, when the conditional drift, second moment and `q`-th
moment of the increment `Δ` are controlled given a σ-algebra that knows `Z`. -/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MatrixChaos

/-- One-sided second-order Taylor bound for `‖·‖^q`. -/
private theorem condRecursion_taylor {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {q : ℝ} (hq : 2 ≤ q) (x y : F) :
    ‖x + y‖ ^ q ≤ ‖x‖ ^ q + q * (‖x‖ ^ (q - 2) * ⟪x, y⟫) +
      q * (q - 1) * 2 ^ (q - 2) * (‖x‖ ^ (q - 2) * ‖y‖ ^ 2 + ‖y‖ ^ q) := by
  have hq0 : 0 < q := by linarith
  -- The symmetric bound is the matrix one, applied to diagonal matrices of coordinates.
  let e := (stdOrthonormalBasis ℝ F).repr
  let M (v : F) : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
    Matrix.diagonal fun i => e v i
  have hM (v : F) : frobNorm (M v) = ‖v‖ := by
    rw [← e.norm_map, EuclideanSpace.norm_eq, frobNorm, frob_eq_sum_entries]
    simp only [M, Matrix.diagonal_apply, ← pow_two, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Real.norm_eq_abs, sq_abs]
  have hadd : M x + M y = M (x + y) := by
    simp only [M, map_add, Matrix.diagonal_add, PiLp.add_apply]
  have hsub : M x - M y = M (x - y) := by
    simp only [M, map_sub, Matrix.diagonal_sub, PiLp.sub_apply]
  have hsym := frobNorm_rpow_add_sub_le hq (M x) (M y)
  rw [hadd, hsub] at hsym
  simp only [hM] at hsym
  have htan : ‖x‖ ^ q - q * (‖x‖ ^ (q - 2) * ⟪x, y⟫) ≤ ‖x - y‖ ^ q := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [norm_zero, Real.zero_rpow hq0.ne', inner_zero_left, mul_zero, sub_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hB := one_add_mul_self_le_rpow_one_add (s := ‖x - y‖ / ‖x‖ - 1)
      (by linarith [div_nonneg (norm_nonneg (x - y)) hr.le]) (p := q) (by linarith)
    rw [add_sub_cancel, Real.div_rpow (norm_nonneg _) hr.le,
      le_div_iff₀ (Real.rpow_pos_of_pos hr _)] at hB
    have hsplit : ‖x‖ ^ q = ‖x‖ ^ (q - 2) * ‖x‖ ^ 2 := by
      rw [← Real.rpow_add_natCast hr.ne']
      norm_num
    have hcs := real_inner_le_norm x (x - y)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hcs
    refine le_trans ?_ hB
    have he : (1 + q * (‖x - y‖ / ‖x‖ - 1)) * ‖x‖ ^ q =
        ‖x‖ ^ q + q * (‖x‖ ^ (q - 2) * (‖x‖ * ‖x - y‖ - ‖x‖ ^ 2)) := by
      rw [hsplit]
      field_simp
    rw [he, sub_eq_add_neg, ← mul_neg, ← mul_neg]
    gcongr
    linarith
  have hsum : (‖x‖ + ‖y‖) ^ (q - 2) ≤ 2 ^ (q - 2) * (‖x‖ ^ (q - 2) + ‖y‖ ^ (q - 2)) := by
    have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
        (a + b) ^ (q - 2) ≤ 2 ^ (q - 2) * (a ^ (q - 2) + b ^ (q - 2)) := calc
      _ ≤ (2 * b) ^ (q - 2) :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (sub_nonneg.mpr hq)
      _ = 2 ^ (q - 2) * b ^ (q - 2) := Real.mul_rpow (by norm_num) hb
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact aux _ _ (norm_nonneg _) (norm_nonneg _) h
    · simpa only [add_comm] using aux _ _ (norm_nonneg _) (norm_nonneg _) h
  have hy : ‖y‖ ^ (q - 2) * ‖y‖ ^ 2 = ‖y‖ ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add' (norm_nonneg _) (by linarith : q - 2 + 2 ≠ 0),
      sub_add_cancel]
  have hrem := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖y‖))
    (show 0 ≤ q * (q - 1) from mul_nonneg hq0.le (by linarith))
  rw [mul_assoc _ _ (‖y‖ ^ 2), add_mul, hy] at hrem
  linear_combination 2 * hsym + htan + hrem

section Moments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hölder's inequality in the form used for the mixed moments. -/
private theorem condRecursion_holder {q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) {a w : Ω → ℝ}
    (ha₀ : ∀ ω, 0 ≤ a ω) (hw₀ : ∀ ω, 0 ≤ w ω) (ha : MemLp a (ENNReal.ofReal q) P)
    (hw : MemLp w (ENNReal.ofReal (q / r)) P) :
    Integrable (fun ω => a ω ^ (q - r) * w ω) P ∧
      ∫ ω, a ω ^ (q - r) * w ω ∂P ≤
        (∫ ω, a ω ^ q ∂P) ^ ((q - r) / q) * (∫ ω, w ω ^ (q / r) ∂P) ^ (r / q) := by
  have hq : 0 < q := hr.trans_le hrq
  rcases hrq.eq_or_lt with rfl | h
  · rw [div_self hr.ne', ENNReal.ofReal_one, memLp_one_iff_integrable] at hw
    simp only [sub_self, Real.rpow_zero, one_mul, zero_div, div_self hr.ne', Real.rpow_one]
    exact ⟨hw, le_rfl⟩
  have hqr : 0 < q - r := sub_pos.mpr h
  have hc : (q / (q - r)).HolderConjugate (q / r) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hqr).2 (by linarith), ?_⟩
    rw [inv_div, inv_div, ← add_div, sub_add_cancel, div_self hq.ne']
  have haw : MemLp (fun ω => a ω ^ (q - r)) (ENNReal.ofReal (q / (q - r))) P := by
    simpa only [Real.norm_of_nonneg (ha₀ _), ENNReal.toReal_ofReal hqr.le,
      ENNReal.ofReal_div_of_pos hqr] using ha.norm_rpow_div (ENNReal.ofReal (q - r))
  have := hc.ennrealOfReal
  refine ⟨haw.integrable_mul hw, ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all _ fun ω => Real.rpow_nonneg (ha₀ ω) (q - r)) (ae_of_all _ hw₀) haw hw
  have hpow (ω : Ω) : (a ω ^ (q - r)) ^ (q / (q - r)) = a ω ^ q := by
    rw [← Real.rpow_mul (ha₀ ω), mul_div_cancel₀ _ hqr.ne']
  simpa only [hpow, one_div, inv_div] using hh

/-- Integrate a conditional bound against a nonnegative weight known at the earlier time. -/
private theorem condRecursion_integral_mul_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {w f g : Ω → ℝ} (hw : StronglyMeasurable[m] w) (hw₀ : ∀ ω, 0 ≤ w ω)
    (hf : Integrable f P) (hwf : Integrable (fun ω => w ω * f ω) P)
    (hwg : Integrable (fun ω => w ω * g ω) P) (h : P[f | m] ≤ᵐ[P] g) :
    ∫ ω, w ω * f ω ∂P ≤ ∫ ω, w ω * g ω ∂P := by
  have hpull : P[fun ω => w ω * f ω | m] =ᵐ[P] fun ω => w ω * P[f | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hw hwf hf
  rw [← integral_condExp (μ := P) (f := fun ω => w ω * f ω) hm]
  refine integral_mono_ae integrable_condExp hwg ?_
  filter_upwards [hpull, h] with ω h₁ h₂
  rw [h₁]
  exact mul_le_mul_of_nonneg_left h₂ (hw₀ ω)

/-- The change of the `q`-th moment over one step `Z ↦ Z + Δ`, from conditional bounds on the
increment given a σ-algebra `m` that knows `Z`. -/
theorem condRecursion_step {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {q K T δ : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδT : δ ≤ T)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z Δ : Ω → F} {α β γ : Ω → ℝ}
    (hZm : StronglyMeasurable[m] Z) (hZ : MemLp Z (ENNReal.ofReal q) P)
    (hΔ : MemLp Δ (ENNReal.ofReal q) P) (hα₀ : ∀ ω, 0 ≤ α ω) (hβ₀ : ∀ ω, 0 ≤ β ω)
    (hγ₀ : ∀ ω, 0 ≤ γ ω)
    (hα : MemLp α (ENNReal.ofReal q) P) (hγ : MemLp γ (ENNReal.ofReal (q / 2)) P)
    (hβ : Integrable β P)
    (h₁ : P[fun ω => ⟪Z ω, Δ ω⟫ | m] ≤ᵐ[P] fun ω => K * δ * ‖Z ω‖ ^ 2 + ‖Z ω‖ * α ω)
    (h₂ : P[fun ω => ‖Δ ω‖ ^ 2 | m] ≤ᵐ[P] fun ω => K * δ * ‖Z ω‖ ^ 2 + γ ω)
    (h₃ : P[fun ω => ‖Δ ω‖ ^ q | m] ≤ᵐ[P] fun ω => K * δ ^ (q / 2) * ‖Z ω‖ ^ q + β ω) :
    ∫ ω, ‖Z ω + Δ ω‖ ^ q ∂P ≤ (∫ ω, ‖Z ω‖ ^ q ∂P) +
      (q + q * (q - 1) * 2 ^ (q - 2)) * (K * (2 + T ^ (q / 2 - 1)) + 1) *
        (δ * (∫ ω, ‖Z ω‖ ^ q ∂P) +
          (∫ ω, ‖Z ω‖ ^ q ∂P) ^ ((q - 1) / q) * (∫ ω, α ω ^ q ∂P) ^ (1 / q) +
          (∫ ω, ‖Z ω‖ ^ q ∂P) ^ ((q - 2) / q) * (∫ ω, γ ω ^ (q / 2) ∂P) ^ (2 / q) +
          ∫ ω, β ω ∂P) := by
  let _ : MeasurableSpace Ω := mΩ
  have hq0 : 0 < q := by linarith
  have hT : 0 ≤ T := hδ.trans hδT
  have hp : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have hZq : Integrable (fun ω => ‖Z ω‖ ^ q) P := by
    simpa only [hp] using hZ.integrable_norm_rpow'
  have hΔq : Integrable (fun ω => ‖Δ ω‖ ^ q) P := by
    simpa only [hp] using hΔ.integrable_norm_rpow'
  have hZ2 := hZ.mono_exponent h2q
  have hΔ2 := hΔ.mono_exponent h2q
  have hinner : Integrable (fun ω => ⟪Z ω, Δ ω⟫) P :=
    (hZ2.norm.integrable_mul hΔ2.norm).mono'
      (hZ2.aestronglyMeasurable.inner hΔ2.aestronglyMeasurable)
      (ae_of_all _ fun ω => norm_inner_le_norm (Z ω) (Δ ω))
  have hsq : Integrable (fun ω => ‖Δ ω‖ ^ 2) P := hΔ2.integrable_norm_pow two_ne_zero
  have hsqLp : MemLp (fun ω => ‖Δ ω‖ ^ 2) (ENNReal.ofReal (q / 2)) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat] using hΔ.norm_rpow_div 2
  let w (ω : Ω) : ℝ := ‖Z ω‖ ^ (q - 2)
  have hw : StronglyMeasurable[m] w :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hq)).comp_stronglyMeasurable hZm.norm
  have hw₀ (ω : Ω) : 0 ≤ w ω := Real.rpow_nonneg (norm_nonneg _) _
  have hw2 (ω : Ω) : w ω * ‖Z ω‖ ^ 2 = ‖Z ω‖ ^ q := by
    dsimp only [w]
    rw [← Real.rpow_two, ← Real.rpow_add' (norm_nonneg _) (by linarith : q - 2 + 2 ≠ 0),
      sub_add_cancel]
  have hw1 (ω : Ω) : w ω * ‖Z ω‖ = ‖Z ω‖ ^ (q - 1) := by
    dsimp only [w]
    rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith : q - 2 + 1 ≠ 0)]
    ring_nf
  -- the three mixed moments
  obtain ⟨haI, hab⟩ := condRecursion_holder one_pos (by linarith : (1 : ℝ) ≤ q)
    (fun ω => norm_nonneg (Z ω)) hα₀ hZ.norm (by rwa [div_one])
  simp only [div_one] at hab
  obtain ⟨hgI, hgb⟩ := condRecursion_holder two_pos hq (fun ω => norm_nonneg (Z ω)) hγ₀ hZ.norm hγ
  have hqI : Integrable (fun ω => w ω * ‖Δ ω‖ ^ 2) P :=
    (condRecursion_holder two_pos hq (fun ω => norm_nonneg (Z ω)) (fun ω => sq_nonneg ‖Δ ω‖)
      hZ.norm hsqLp).1
  have hlI : Integrable (fun ω => w ω * ⟪Z ω, Δ ω⟫) P := by
    refine ((condRecursion_holder one_pos (by linarith : (1 : ℝ) ≤ q)
      (fun ω => norm_nonneg (Z ω)) (fun ω => norm_nonneg (Δ ω)) hZ.norm
      (by rw [div_one]; exact hΔ.norm)).1).mono'
      ((hw.mono hm).aestronglyMeasurable.mul hinner.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw₀ ω), ← hw1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hw₀ ω)
  have hlg (ω : Ω) : w ω * (K * δ * ‖Z ω‖ ^ 2 + ‖Z ω‖ * α ω) =
      K * δ * ‖Z ω‖ ^ q + ‖Z ω‖ ^ (q - 1) * α ω := by
    rw [← hw2, ← hw1]
    ring
  have hqg (ω : Ω) : w ω * (K * δ * ‖Z ω‖ ^ 2 + γ ω) =
      K * δ * ‖Z ω‖ ^ q + ‖Z ω‖ ^ (q - 2) * γ ω := by
    rw [← hw2]
    dsimp only [w]
    ring
  have hl : ∫ ω, w ω * ⟪Z ω, Δ ω⟫ ∂P ≤
      K * δ * (∫ ω, ‖Z ω‖ ^ q ∂P) + ∫ ω, ‖Z ω‖ ^ (q - 1) * α ω ∂P := by
    rw [← integral_const_mul, ← integral_add (hZq.const_mul _) haI]
    simp only [← hlg]
    refine condRecursion_integral_mul_le hm hw hw₀ hinner hlI ?_ h₁
    simp only [hlg]
    exact (hZq.const_mul _).add haI
  have hs : ∫ ω, w ω * ‖Δ ω‖ ^ 2 ∂P ≤
      K * δ * (∫ ω, ‖Z ω‖ ^ q ∂P) + ∫ ω, ‖Z ω‖ ^ (q - 2) * γ ω ∂P := by
    rw [← integral_const_mul, ← integral_add (hZq.const_mul _) hgI]
    simp only [← hqg]
    refine condRecursion_integral_mul_le hm hw hw₀ hsq hqI ?_ h₂
    simp only [hqg]
    exact (hZq.const_mul _).add hgI
  have hp' : ∫ ω, ‖Δ ω‖ ^ q ∂P ≤
      K * δ ^ (q / 2) * (∫ ω, ‖Z ω‖ ^ q ∂P) + ∫ ω, β ω ∂P := by
    rw [← integral_const_mul, ← integral_add (hZq.const_mul _) hβ,
      ← integral_condExp (μ := P) (f := fun ω => ‖Δ ω‖ ^ q) hm]
    exact integral_mono_ae integrable_condExp ((hZq.const_mul _).add hβ) h₃
  have hsumq : Integrable (fun ω => ‖Z ω + Δ ω‖ ^ q) P := by
    simpa only [hp, Pi.add_apply] using (hZ.add hΔ).integrable_norm_rpow'
  let A := q * (q - 1) * (2 : ℝ) ^ (q - 2)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hq0.le (by linarith)) (by positivity)
  have hI₁ : Integrable (fun ω => ‖Z ω‖ ^ q + q * (w ω * ⟪Z ω, Δ ω⟫)) P :=
    hZq.add (hlI.const_mul q)
  have hI₂ : Integrable (fun ω => A * (w ω * ‖Δ ω‖ ^ 2 + ‖Δ ω‖ ^ q)) P :=
    (hqI.add hΔq).const_mul A
  have hstep := integral_mono (μ := P) hsumq (hI₁.add hI₂)
    (fun ω => condRecursion_taylor hq (Z ω) (Δ ω))
  rw [integral_add' hI₁ hI₂, integral_add hZq (hlI.const_mul q), integral_const_mul,
    integral_const_mul, integral_add hqI hΔq] at hstep
  have hδq : δ ^ (q / 2) ≤ T ^ (q / 2 - 1) * δ := by
    have he : δ ^ (q / 2) = δ ^ (q / 2 - 1) * δ := by
      rw [← Real.rpow_add_one' hδ (by linarith : q / 2 - 1 + 1 ≠ 0), sub_add_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hδT (by linarith)) hδ
  set M := ∫ ω, ‖Z ω‖ ^ q ∂P
  have hM : 0 ≤ M := integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ ∫ ω, β ω ∂P := integral_nonneg hβ₀
  set a := (∫ ω, α ω ^ q ∂P) ^ (1 / q)
  set g := (∫ ω, γ ω ^ (q / 2) ∂P) ^ (2 / q)
  have ha : 0 ≤ M ^ ((q - 1) / q) * a := mul_nonneg (Real.rpow_nonneg hM _)
    (Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hα₀ ω) _) _)
  have hg : 0 ≤ M ^ ((q - 2) / q) * g := mul_nonneg (Real.rpow_nonneg hM _)
    (Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hγ₀ ω) _) _)
  have hT' : 0 ≤ T ^ (q / 2 - 1) := Real.rpow_nonneg hT _
  have hl' := mul_le_mul_of_nonneg_left (hl.trans (add_le_add le_rfl hab)) hq0.le
  have hp'' : ∫ ω, ‖Δ ω‖ ^ q ∂P ≤ K * (T ^ (q / 2 - 1) * δ) * M + ∫ ω, β ω ∂P :=
    hp'.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδq hK) hM)
      le_rfl)
  have hs' := mul_le_mul_of_nonneg_left (add_le_add (hs.trans (add_le_add le_rfl hgb)) hp'') hA
  refine (hstep.trans (add_le_add (add_le_add le_rfl hl') hs')).trans ?_
  change _ ≤ M + (q + A) * (K * (2 + T ^ (q / 2 - 1)) + 1) *
    (δ * M + M ^ ((q - 1) / q) * a + M ^ ((q - 2) / q) * g + ∫ ω, β ω ∂P)
  set a' := M ^ ((q - 1) / q) * a
  set g' := M ^ ((q - 2) / q) * g
  set b := ∫ ω, β ω ∂P
  set c := (q + A) * (K * (2 + T ^ (q / 2 - 1)) + 1)
  have hKT : 0 ≤ K * (2 + T ^ (q / 2 - 1)) := mul_nonneg hK (by linarith)
  have hqc : q ≤ c := (le_add_of_nonneg_right hA).trans
    (le_mul_of_one_le_right (add_nonneg hq0.le hA) (le_add_of_nonneg_left hKT))
  have hAc : A ≤ c := (le_add_of_nonneg_left hq0.le).trans
    (le_mul_of_one_le_right (add_nonneg hq0.le hA) (le_add_of_nonneg_left hKT))
  have hδc : q * K + A * K * (1 + T ^ (q / 2 - 1)) ≤ c := by
    have e : c = q * K + A * K * (1 + T ^ (q / 2 - 1)) +
        (q * K * (1 + T ^ (q / 2 - 1)) + A * K + q + A) := by
      dsimp only [c]
      ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  linear_combination mul_le_mul_of_nonneg_right hδc (mul_nonneg hδ hM) +
    mul_le_mul_of_nonneg_right hqc ha + mul_le_mul_of_nonneg_right hAc hg +
    mul_le_mul_of_nonneg_right hAc hb

end Moments

end MatrixChaos
