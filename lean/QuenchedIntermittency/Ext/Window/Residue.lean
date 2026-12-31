module

public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Range.Choice
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Proof.Induction.Numerical
import AnomalousScaling.Proof.Induction.Step
import QuenchedIntermittency.Moments.Scales.Residue.Main

/-!
# Comparison along a residue in the pressure range

`sections/03-moments.tex:115–135`, Lemma 5.5(a).
Use the first-scale estimate and normalized recurrence of *The multifractal structure* §6.1.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The first-scale and normalized-ratio conclusions of AZ's pressure induction
give the logarithmic comparison between any two scales on a residue. The
constants `C` and `D` are the constants of those AZ estimates. -/
theorem qwindow_residue_comparison_of_growth {d : ℕ} (M : ABKModel d)
    (hrot : IsRotationInvariant M) {cstar κ γ p C D : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hγ : γ ∈ Set.Ioc 0 (1 / 256)) (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hC : 1 ≤ C) (hD : 1 ≤ D)
    {h J : ℕ} (hh : (h : ℤ) = blockLength κ γ) (hJ : 1 ≤ J) (hγh : γ * h ≤ Real.sqrt γ)
    (hsmall : C * Real.sqrt γ ≤ 1 / 8) (n : ℤ) (e' : Vec d) (he' : vecNorm e' = 1)
    (r : Fin h) (β : ℕ → ℝ)
    (hβ : ∀ a, |β a| ≤ C * Real.sqrt γ) :
    let m (g : ℕ) := n + 2 + (g : ℤ)
    let x (g : ℕ) := structureFunction M n e' e' p (m g)
    let X (a : ℕ) := x ((r : ℕ) + a * h)
    let Δ (a : ℕ) := tau M.nu γ cstar (m ((r : ℕ) + (a - 1) * h)) h
    let y (a : ℕ) := (X a).toReal / (1 + β a) ^ p
    (∀ g : ℕ, (g : ℤ) ≤ J * blockLength κ γ →
      0 < (x g).toReal ∧ |Real.log (x g).toReal| ≤ C * p * Real.sqrt γ) →
    (∀ a a', a ≤ a' → 0 < X a ∧ X a < ⊤ ∧
      X a ≤ ENNReal.ofReal (3 / 2) * X a' ∧ x 0 ≤ ENNReal.ofReal (3 / 2) * X a') →
    (∀ a, J ≤ a → 0 < y (a - 1) ∧
       |y a / y (a - 1) - Real.exp (growthExponent d p * Δ a)| ≤ D * p ^ 2 * γ) →
    MonotoneOn y (Set.Ici (J - 1)) →
    ∀ b₁ b : ℕ, b₁ ≤ b →
      let m₁ := m ((r : ℕ) + b₁ * h)
      let m₂ := m ((r : ℕ) + b * h)
      let S₁ := structureFn M e' p m₁ n (by dsimp only [m₁, m]; omega)
      let S₂ := structureFn M e' p m₂ n (by dsimp only [m₂, m]; omega)
      0 < S₁ ∧ S₁ < ⊤ ∧ 0 < S₂ ∧ S₂ < ⊤ ∧
      |Real.log (S₂.toReal / S₁.toReal) -
        growthExponent d p * tau M.nu γ cstar m₁ (m₂ - m₁).toNat| ≤
        (6 * C + 4 * J + D) * p * Real.sqrt γ +
          (6 * C + 4 * J + D) * ((b : ℝ) - b₁) * p ^ 2 * γ := by
  intro m x X Δ y hfirst hpos hstep hmono b₁ b hb m₁ m₂ S₁ S₂
  let A := growthExponent d p
  let T (a : ℕ) := tau M.nu γ cstar (n + 2) ((r : ℕ) + a * h)
  let F (a : ℕ) := Real.log (X a).toReal - A * T a
  let G (a : ℕ) := Real.log (y a) - A * T a
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 ≤ A := by dsimp [A, growthExponent]; positivity
  have hA₁ : A ≤ p := (Constants.growthExponent_bounds_of_one_le d hp).2.1.trans
    (by nlinarith only [mul_nonneg hp₀.le (sub_nonneg.mpr hp₂)])
  have hL₀ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL : Real.log 3 ≤ 2 := Real.log_three_lt_d9.le.trans (by norm_num)
  obtain ⟨hadd, hbounds, _, _⟩ := tau_properties cstar hcstar γ hγ M.nu M.nu_pos
  have hγ₀ : 0 ≤ γ := hγ.1.le
  have hτ₀ (l : ℤ) (g : ℕ) : 0 ≤ tau M.nu γ cstar l g := by
    have hc : 0 < cstar := hcstar.1
    exact (by unfold molecularRatio; positivity : 0 ≤
      Real.log 3 * γ * g / (1 + molecularRatio M.nu γ cstar l)).trans (hbounds l g).1
  have hT (a a' : ℕ) (ha : a ≤ a') :
      T a' - T a = tau M.nu γ cstar (m ((r : ℕ) + a * h)) ((a' - a) * h) := by
    have H := hadd (n + 2) ((r : ℕ) + a * h) ((a' - a) * h)
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' ha] at H
    exact sub_eq_of_eq_add' H
  have hF (a : ℕ) (ha : a < J) : |F a| ≤ (C + 2 * J) * p * Real.sqrt γ := by
    have hm : (r : ℕ) + a * h ≤ J * h := by
      calc
        _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; have := r.isLt; omega
        _ ≤ J * h := Nat.mul_le_mul_right _ ha
    have hfirst' := (hfirst _ (by rw [← hh]; exact_mod_cast hm)).2
    have hg : ((↑(r.val + a * h) : ℝ)) ≤ (J : ℝ) * h := by exact_mod_cast hm
    have hT' : T a ≤ 2 * (J : ℝ) * Real.sqrt γ := calc
      _ ≤ Real.log 3 * γ * ((r : ℕ) + a * h : ℕ) := (hbounds _ _).2
      _ ≤ 2 * γ * ((J : ℝ) * h) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL hγ.1.le) hg (by positivity) (by positivity)
      _ = 2 * (J : ℝ) * (γ * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hγh (by positivity)
    have hAT := mul_le_mul hA₁ hT' (hτ₀ _ _) hp₀.le
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hA₀ (hτ₀ _ _))]
    dsimp only [X]
    nlinarith only [hfirst', hAT]
  have hx (a : ℕ) : 0 < (X a).toReal :=
    ENNReal.toReal_pos (hpos a a le_rfl).1.ne' (hpos a a le_rfl).2.1.ne
  have hβ₀ (a : ℕ) : 0 < 1 + β a := by
    have hh := (abs_le.mp ((hβ a).trans hsmall)).1
    linarith only [hh]
  have hy (a : ℕ) : 0 < y a := div_pos (hx a) (Real.rpow_pos_of_pos (hβ₀ a) p)
  have hFG (a : ℕ) : F a = G a + p * Real.log (1 + β a) := by
    dsimp only [F, G, y]
    rw [Real.log_div (hx a).ne' (Real.rpow_pos_of_pos (hβ₀ a) p).ne', Real.log_rpow (hβ₀ a)]
    ring
  have hinc (a : ℕ) (ha : J ≤ a) : |G a - G (a - 1)| ≤ D * p ^ 2 * γ := by
    have hΔ : T a - T (a - 1) = Δ a := by
      rw [hT (a - 1) a (Nat.sub_le ..), Nat.sub_sub_self (by omega : 1 ≤ a), one_mul]
    have hratio : 1 ≤ y a / y (a - 1) := (one_le_div (hy _)).mpr
      (hmono (show J - 1 ≤ a - 1 by omega) (show J - 1 ≤ a by omega) (Nat.sub_le ..))
    have hE : 1 ≤ Real.exp (A * Δ a) := Real.one_le_exp (mul_nonneg hA₀ (hτ₀ _ _))
    have H := (Moments.qiscaleA_abs_log_sub_log_le hratio hE).trans (hstep a ha).2
    rw [Real.log_div (hy a).ne' (hy _).ne', Real.log_exp, ← hΔ] at H
    convert H using 2
    dsimp only [G]
    ring
  have hlate {u v : ℕ} (hu : J - 1 ≤ u) (huv : u ≤ v) :
      |F v - F u| ≤ 4 * C * p * Real.sqrt γ + ((v : ℝ) - u) * (D * p ^ 2 * γ) := by
    have H := Proof.residue_abs_diff_le G huv (D := D * p ^ 2 * γ) fun i hi _ ↦ hinc i (by omega)
    rw [Nat.cast_sub huv] at H
    have hlog (a : ℕ) : |Real.log (1 + β a)| ≤ 2 * (C * Real.sqrt γ) :=
      (Proof.residue_log_mean hsmall (hβ a)).2
    have hcorr := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hlog v) (hlog u))) hp₀.le
    rw [hFG v, hFG u, show G v + p * Real.log (1 + β v) - (G u + p * Real.log (1 + β u)) =
      (G v - G u) + p * (Real.log (1 + β v) - Real.log (1 + β u)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hp₀.le]
    linarith only [H, hcorr]
  let k := max b₁ (min b (J - 1))
  have hk₁ : b₁ ≤ k := le_max_left ..
  have hk₂ : k ≤ b := max_le hb (min_le_left ..)
  have hearly : |F k - F b₁| ≤ 2 * (C + 2 * J) * p * Real.sqrt γ := by
    rcases hk₁.eq_or_lt with heq | hlt
    · rw [heq, sub_self, abs_zero]; positivity
    · have hJ' : k < J := by dsimp [k] at hlt ⊢; omega
      exact (abs_sub ..).trans ((add_le_add (hF k hJ') (hF b₁ (hlt.trans hJ'))).trans_eq (by ring))
  have hlate' : |F b - F k| ≤ 4 * C * p * Real.sqrt γ + ((b : ℝ) - k) * (D * p ^ 2 * γ) := by
    rcases hk₂.eq_or_lt with heq | hlt
    · rw [heq, sub_self, abs_zero, sub_self, zero_mul, add_zero]; positivity
    · exact hlate (by dsimp [k] at hlt ⊢; omega) hk₂
  have hbudget := (abs_sub_le (F b) (F k) (F b₁)).trans (add_le_add hlate' hearly)
  have hclock : T b - T b₁ = tau M.nu γ cstar m₁ (m₂ - m₁).toNat := by
    rw [hT b₁ b hb]
    have he : m₂ - m₁ = (((b - b₁) * h : ℕ) : ℤ) := by
      dsimp only [m₁, m₂, m]
      push_cast [Nat.cast_sub hb]
      ring
    rw [he, Int.toNat_natCast]
  have hS (a : ℕ) (ha : n + 2 ≤ m ((r : ℕ) + a * h)) :
      X a = structureFn M e' p (m ((r : ℕ) + a * h)) n ha :=
    structureFunction_eq_cellAvg_of_pos M hrot ha he' he' hp₀
  have hS₁ : X b₁ = S₁ := hS b₁ (by dsimp only [m]; omega)
  have hS₂ : X b = S₂ := hS b (by dsimp only [m]; omega)
  refine ⟨hS₁ ▸ (hpos b₁ b₁ le_rfl).1, hS₁ ▸ (hpos b₁ b₁ le_rfl).2.1,
    hS₂ ▸ (hpos b b le_rfl).1, hS₂ ▸ (hpos b b le_rfl).2.1, ?_⟩
  rw [← hS₁, ← hS₂, Real.log_div (hx _).ne' (hx _).ne', ← hclock,
    show Real.log (X b).toReal - Real.log (X b₁).toReal - A * (T b - T b₁) =
      F b - F b₁ by dsimp [F]; ring]
  have hk : (b₁ : ℝ) ≤ k := by exact_mod_cast hk₁
  have hr : (b₁ : ℝ) ≤ b := by exact_mod_cast hb
  have hh' := mul_le_mul_of_nonneg_right (sub_le_sub_left hk (b : ℝ))
    (show 0 ≤ D * p ^ 2 * γ by positivity)
  have hcoef := mul_le_mul_of_nonneg_right (show D ≤ 6 * C + 4 * (J : ℝ) + D by linarith only [hC, Nat.cast_nonneg (α := ℝ) J])
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg p)) hγ₀)
  have hDpad : 0 ≤ D * p * Real.sqrt γ := by positivity
  linarith only [hbudget, hh', hcoef, hDpad]

end QuenchedIntermittency
