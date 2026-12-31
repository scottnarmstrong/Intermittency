module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import SpontaneousStochasticity.Composite.MomentPower

/-! # The Hölder estimate for the centered flux residual -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

private theorem omission_response_majorant
    {C δ H L E D : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    let G := 1 + H / δ + L + E / δ + D
    D * Real.sqrt (2 * (C * (1 + H * L) * (E ^ 2 + (1 + L) ^ 2 * H ^ 2))) ≤
      Real.sqrt (20 * C) * δ * G ^ 4 := by
  intro G
  have hnH := div_nonneg hH hδ.le
  have hnE := div_nonneg hE hδ.le
  have hG₁ : 1 ≤ G := by dsimp [G]; linarith
  have hG : 0 ≤ G := zero_le_one.trans hG₁
  have hHG : H ≤ δ * G := by
    have hh : H / δ ≤ G := by dsimp [G]; linarith
    exact (div_le_iff₀ hδ).mp hh |>.trans_eq (mul_comm G δ)
  have hEG : E ≤ δ * G := by
    have hh : E / δ ≤ G := by dsimp [G]; linarith
    exact (div_le_iff₀ hδ).mp hh |>.trans_eq (mul_comm G δ)
  have hLG : 1 + L ≤ G := by dsimp [G]; linarith
  have hDG : D ≤ G := by dsimp [G]; linarith
  have hprod : 1 + H * L ≤ 2 * G ^ 2 := by
    have hH' : H ≤ G := hHG.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ₁ hG)
    have hL' : L ≤ G := (le_add_of_nonneg_left zero_le_one).trans hLG
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hG₁)
      (by simpa only [pow_two] using mul_le_mul hH' hL' hL hG)
  have hsquare : E ^ 2 + (1 + L) ^ 2 * H ^ 2 ≤ 5 * δ ^ 2 * G ^ 4 := by
    have hE₂ : E ^ 2 ≤ δ ^ 2 * G ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hE hEG 2
    have hH₂ : H ^ 2 ≤ δ ^ 2 * G ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hH hHG 2
    have hL₂ := pow_le_pow_left₀ (add_nonneg zero_le_one hL) hLG 2
    have hGpow : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG₁ (by decide)
    have hEH : E ^ 2 + (1 + L) ^ 2 * H ^ 2 ≤ δ ^ 2 * G ^ 4 + δ ^ 2 * G ^ 4 := by
      apply add_le_add (hE₂.trans (mul_le_mul_of_nonneg_left hGpow (sq_nonneg δ)))
      calc
        _ ≤ G ^ 2 * (δ ^ 2 * G ^ 2) := mul_le_mul hL₂ hH₂ (sq_nonneg H) (sq_nonneg G)
        _ = _ := by rw [mul_left_comm, ← pow_add]
    rw [← two_mul] at hEH
    rw [mul_assoc]
    exact hEH.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hsq :
      2 * (C * (1 + H * L) * (E ^ 2 + (1 + L) ^ 2 * H ^ 2)) ≤
        (Real.sqrt (20 * C) * δ * G ^ 3) ^ 2 := by
    calc
      _ ≤ 2 * (C * (2 * G ^ 2) * (5 * δ ^ 2 * G ^ 4)) := by gcongr
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
  calc
    _ ≤ G * (Real.sqrt (20 * C) * δ * G ^ 3) := by
      apply mul_le_mul hDG _ (Real.sqrt_nonneg _) hG
      exact (Real.sqrt_le_iff).2 ⟨by positivity, hsq⟩
    _ = _ := by ring

/-- Order-32 moments of the two small defects and the two bounded gauges
give the order-8 bound in sections/05-contraction.tex:226–227. All inputs
are the actual factors in the normalized pointwise flux estimate. -/
theorem omission_centered_flux_moment {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Ω → V} (hr : AEStronglyMeasurable r μ)
    {H L E D : Ω → ℝ} {C δ A : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : 0 ≤ A)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ H ω ∧ 0 ≤ L ω ∧ 0 ≤ E ω ∧ 0 ≤ D ω)
    (hH : eLpNorm H 32 μ ≤ ENNReal.ofReal (A * δ))
    (hL : eLpNorm L 32 μ ≤ ENNReal.ofReal A)
    (hE : eLpNorm E 32 μ ≤ ENNReal.ofReal (A * δ))
    (hD : eLpNorm D 32 μ ≤ ENNReal.ofReal A)
    (hpoint : ∀ᵐ ω ∂μ, ‖r ω‖ ≤ D ω * Real.sqrt
      (2 * (C * (1 + H ω * L ω) * (E ω ^ 2 + (1 + L ω) ^ 2 * H ω ^ 2)))) :
    MemLp r 8 μ ∧ eLpNorm r 8 μ ≤ ENNReal.ofReal (Real.sqrt (20 * C) * (1 + 4 * A) ^ 4 * δ) := by
  let G (ω : Ω) := 1 + H ω / δ + L ω + E ω / δ + D ω
  let B := ENNReal.ofReal A
  have hH' := Composite.composite_eLpNorm_div_le hδ hH
  have hE' := Composite.composite_eLpNorm_div_le hδ hE
  have hadd {X Y : Ω → ℝ} {a b : ℝ≥0∞}
      (hX : eLpNorm X 32 μ ≤ a) (hY : eLpNorm Y 32 μ ≤ b) :
      eLpNorm (X + Y) 32 μ ≤ a + b :=
    (eLpNorm_add_le (by norm_num)).trans (add_le_add hX hY)
  have hc : eLpNorm (fun _ : Ω => (1 : ℝ)) 32 μ ≤ 1 := by
    rw [eLpNorm_const' _ (by norm_num) (by norm_num), measure_univ, ENNReal.one_rpow, mul_one, enorm_one]
  have hsum : eLpNorm G 32 μ ≤ ENNReal.ofReal (1 + 4 * A) := by
    calc
      _ ≤ (((1 + B) + B) + B) + B := hadd (hadd (hadd (hadd hc hH') hL) hE') hD
      _ = _ := by
        have he : 1 + 4 * A = (((1 + A) + A) + A) + A := by ring
        rw [he, ENNReal.ofReal_add (by positivity) hA, ENNReal.ofReal_add (by positivity) hA,
          ENNReal.ofReal_add (by positivity) hA, ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
  have hg : MemLp G 32 μ := hsum.trans_lt ENNReal.ofReal_lt_top
  have hpow := eLpNorm_norm_rpow (p := 8) G hg.aestronglyMeasurable (by norm_num : (0 : ℝ) < 4)
  have hnorm : eLpNorm (fun ω => ‖G ω‖ ^ (4 : ℕ)) 8 μ ≤
      ENNReal.ofReal ((1 + 4 * A) ^ 4) := by
    rw [show (fun ω => ‖G ω‖ ^ (4 : ℕ)) = fun ω => ‖G ω‖ ^ (4 : ℝ) by
      funext ω; exact (Real.rpow_natCast _ 4).symm]
    rw [hpow, show (8 : ℝ≥0∞) * ENNReal.ofReal 4 = 32 by norm_num,
      show (eLpNorm G 32 μ) ^ (4 : ℝ) = (eLpNorm G 32 μ) ^ (4 : ℕ) from
        ENNReal.rpow_natCast _ 4, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hsum _
  let M := Real.sqrt (20 * C) * δ
  have hm : 0 ≤ M := by positivity
  have hp : ∀ᵐ ω ∂μ, ‖r ω‖ ≤ ‖(M • (fun ω => ‖G ω‖ ^ (4 : ℕ))) ω‖ := by
    filter_upwards [hn, hpoint] with ω hw hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw
    have hg₀ : 0 ≤ G ω := by dsimp only [G]; positivity
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hm, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hg₀]
    exact hp.trans (omission_response_majorant hC hδ hδ₁ h₁ h₂ h₃ h₄)
  have h := eLpNorm_mono_ae (p := 8) hr hp
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hm] at h
  have hbound := h.trans (mul_le_mul_right hnorm (ENNReal.ofReal M))
  rw [← ENNReal.ofReal_mul hm] at hbound
  have heq : M * (1 + 4 * A) ^ 4 = Real.sqrt (20 * C) * (1 + 4 * A) ^ 4 * δ := by
    dsimp only [M]
    ring
  rw [heq] at hbound
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

end SpontaneousStochasticity.Omit
