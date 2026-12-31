module

public import AnomalousScaling.TwoLevel.B4.AssemblyExpansion

/-!
# Expansions of the variables `Y_{Q,k}` and `Y₂` at one root

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:558-570`). The factors
are the window variables, the cube errors, `1 + |T^f|`, `Ψ`, the descent variable and the
variables of part (a), each with an expansion at the root; the products need the factors at
orders at most `8R`, where `R` is the top order.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ}
  {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {δ : ℕ} {R : ℝ≥0∞}

private theorem twoRem_order_two (hR : 1 ≤ R) : 1 ≤ 2 * R :=
  hR.trans (le_mul_of_one_le_left' one_le_two)

private theorem twoRem_order_ne (hR : 1 ≤ R) : R ≠ 0 := (zero_lt_one.trans_le hR).ne'

/-- `e(1 + e)` for a cube error `e` of degree three, at an order `S` from its bound at `2S`. -/
private theorem twoRem_has_errorProduct {S : ℝ≥0∞} (hS : 1 ≤ S) (hS' : S ≠ ⊤)
    {X : (ℤ → ShellField d) → ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (H : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * S) X b) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 6 0 S (fun ω ↦ X ω * (1 + X ω))
      (b * (1 + b)) := by
  have h1 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * S) (fun ω ↦ 1 + X ω)
      (1 + b) := by
    have hc : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * S) (fun _ ↦ 1) 1 := by
      simpa only [ENNReal.ofReal_one] using TwoRemHas.const (M := M) (CX := CX) (δcnt := δcnt)
        (ε₀ := ε₀) (h := h) (T := T) (V := V) (cV := cV) (s₀ := s₀) (rs := rs) (Ct := Ct)
        (p := p) (D := 3) (a := 0) (twoRem_order_ne (twoRem_order_two hS)) 1
    exact hc.add H zero_le_one hb
  exact H.mul h1 hS hS' hb le_rfl le_rfl

/-- The factor `P_Q` of the shell terms. -/
theorem twoRem_has_shell (hR : 1 ≤ R) (hR' : R ≠ ⊤)
    {Tf es Y₁ Y₂ Yn₁ Yn₂ Ψ : (ℤ → ShellField d) → ℝ≥0∞} {Λ w bT be bY bn bΨ : ℝ}
    (hbT : 0 ≤ bT) (hbe : 0 ≤ be) (hbY : 0 ≤ bY) (hbn : 0 ≤ bn) (hbΨ : 0 ≤ bΨ) (hΛ : 0 ≤ Λ)
    (hw : 0 ≤ w)
    (HT : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 0 0 (2 * R) Tf bT)
    (He : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * (2 * (2 * R))) es be)
    (H1 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * (2 * R)) Y₁ bY)
    (H2 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * (2 * R)) Y₂ bY)
    (Hn1 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * R) Yn₁ bn)
    (Hn2 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * R) Yn₂ bn)
    (HΨ : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 0 0 (2 * R) Ψ bΨ) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (2 * δ + 6) 1 R
      (fun ω ↦ Tf ω * (ENNReal.ofReal Λ * ((es ω * (1 + es ω)) * (Y₁ ω + Y₂ ω)) +
        (Yn₁ ω + Yn₂ ω + Ψ ω + ENNReal.ofReal w)))
      (bT * (Λ * ((be * (1 + be)) * (bY + bY)) + (bn + bn + bΨ + w))) := by
  have h2 : 1 ≤ 2 * R := twoRem_order_two hR
  have h2' : 2 * R ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hR'
  have h4 : 1 ≤ 2 * (2 * R) := twoRem_order_two h2
  have h4' : 2 * (2 * R) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) h2'
  have hee : 0 ≤ be * (1 + be) := mul_nonneg hbe (add_nonneg zero_le_one hbe)
  have hZ := (twoRem_has_errorProduct h4 h4' hbe He).mul
    ((H1.add H2 hbY hbY)) (D := δ + 6) (a := 0) h2 h2' hee (by omega) le_rfl
  have hW := ((Hn1.add Hn2 hbn hbn).add
    (HΨ.mono (Nat.zero_le δ) le_rfl le_rfl le_rfl) (add_nonneg hbn hbn) hbΨ).add
      (TwoRemHas.const (twoRem_order_ne h2) w) (add_nonneg (add_nonneg hbn hbn) hbΨ) hw
  have hZ0 : 0 ≤ be * (1 + be) * (bY + bY) := mul_nonneg hee (add_nonneg hbY hbY)
  have hQ := (hZ.const_mul hΛ).add (hW.mono (show δ ≤ δ + 6 by omega) le_rfl le_rfl le_rfl)
    (mul_nonneg hΛ hZ0) (add_nonneg (add_nonneg (add_nonneg hbn hbn) hbΨ) hw)
  exact HT.mul hQ hR hR' hbT (by omega) (Nat.zero_le _)

/-- The term `E_Q` of a cube of the two upper chains. -/
theorem twoRem_has_upper (hR : 1 ≤ R) (hR' : R ≠ ⊤)
    {Tf e16 Y₁ Y₂ : (ℤ → ShellField d) → ℝ≥0∞} {bT be bY : ℝ}
    (hbT : 0 ≤ bT) (hbe : 0 ≤ be) (hbY : 0 ≤ bY)
    (HT : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 0 0 (2 * R) Tf bT)
    (He : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * (2 * R)) e16 be)
    (H1 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * (2 * R)) Y₁ bY)
    (H2 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * (2 * R)) Y₂ bY) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (2 * δ + 6) 1 R
      (fun ω ↦ Tf ω * (e16 ω * (Y₁ ω + Y₂ ω))) (bT * (be * (bY + bY))) := by
  have h2 : 1 ≤ 2 * R := twoRem_order_two hR
  have h2' : 2 * R ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hR'
  have hZ := He.mul (H1.add H2 hbY hbY) (D := δ + 3) (a := 0) h2 h2' hbe (by omega) le_rfl
  exact HT.mul hZ hR hR' hbT (by omega) (Nat.zero_le _)

/-- The term `E_Q` of a descending cube. -/
theorem twoRem_has_descent (hR : 1 ≤ R) (hR' : R ≠ ⊤)
    {e16 es Yf Y DD : (ℤ → ShellField d) → ℝ≥0∞} {b16 bs bf bA : ℝ}
    (hb16 : 0 ≤ b16) (hbs : 0 ≤ bs) (hbf : 0 ≤ bf) (hbA : 0 ≤ bA)
    (He16 : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * R) e16 b16)
    (Hes : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 (2 * (2 * R)) es bs)
    (Hf : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 0 (2 * (2 * R)) Yf bf)
    (HY : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 1 (2 * (2 * R)) Y bA)
    (HD : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p δ 1 (2 * (2 * R)) DD bA) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (2 * δ + 6) 1 R
      (fun ω ↦ e16 ω * (Yf ω * (Y ω + DD ω)) + es ω * (1 + es ω) * DD ω)
      (b16 * (bf * (bA + bA)) + bs * (1 + bs) * bA) := by
  have h2 : 1 ≤ 2 * R := twoRem_order_two hR
  have h2' : 2 * R ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hR'
  have hZ := Hf.mul (HY.add HD hbA hbA) (D := 2 * δ) (a := 1) h2 h2' hbf (by omega) le_rfl
  have h1 := He16.mul hZ (D := 2 * δ + 6) (a := 1) hR hR' hb16 (by omega) le_rfl
  have hD2 := HD.mono (le_refl δ) (le_refl 1) (R' := 2 * R)
    (le_mul_of_one_le_left' one_le_two) le_rfl
  have h3 := (twoRem_has_errorProduct h2 h2' hbs Hes).mul hD2 (D := 2 * δ + 6) (a := 1) hR hR'
    (mul_nonneg hbs (add_nonneg zero_le_one hbs)) (by omega) le_rfl
  exact h1.add h3 (mul_nonneg hb16 (mul_nonneg hbf (add_nonneg hbA hbA)))
    (mul_nonneg (mul_nonneg hbs (add_nonneg zero_le_one hbs)) hbA)

end AnomalousScaling.TwoLevel
