module

public import QuenchedIntermittency.Lower.Main.Constants
public import ScalarMultifractal.Levels.Parent.Statement
public import ScalarMultifractal.Levels.Surfaces.Scales
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Levels.OneParent.Loss
import ScalarMultifractal.Levels.OneParent.LowerChoice
import ScalarMultifractal.Levels.Parent.GlobalTests

/-!
# The numbers of the tests

Source: `sections/07-levels.tex:96-133` (proof of Proposition 7.5). One polynomial `W` in `m + 1` dominates all
polynomial losses, and `V = 3^k W` all losses, for `m` large.
-/

public section

open Filter Topology QuenchedIntermittency

namespace ScalarMultifractal.Levels.OneParent

open Parent Surfaces

private theorem mul_pow_le {C A x : ℝ} {n N : ℕ} (hx : 1 ≤ x) (hA : 0 ≤ A) (h : C ≤ A) (hn : n ≤ N) : C * x ^ n ≤ A * x ^ N :=
  mul_le_mul h (pow_le_pow_right₀ hx hn) (by positivity) hA

/-- The volumes: `3^{-m-v}` is at most a polynomial. -/
private theorem volume_numbers {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d ≤ 8 * (162000 * d) ^ d * ((m : ℝ) + 1) ^ (7 * d) ∧
      6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) ≤ 162000 * d * ((m : ℝ) + 1) ^ 7 := by
  have hvol := zpow_neg_sub_boxScale_le hd m
  have h1 : (3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2)) ≤ 162000 * d * ((m : ℝ) + 1) ^ 7 := by
    rw [show 4 - (m : ℤ) - (boxScale d m + 2) = 2 + (-(m : ℤ) - boxScale d m) by ring, zpow_add₀ three_ne_zero]
    calc _ ≤ (3 : ℝ) ^ (2 : ℤ) * (18000 * d * ((m : ℝ) + 1) ^ 7) := by gcongr
      _ = _ := by norm_num; ring
  constructor
  · calc _ ≤ 8 * (162000 * d * ((m : ℝ) + 1) ^ 7) ^ d := by gcongr
      _ = _ := by rw [mul_pow _ (((m : ℝ) + 1) ^ 7), ← pow_mul]; ring
  · have : (0 : ℝ) ≤ d * ((m : ℝ) + 1) ^ 7 := by positivity
    linarith

/-- The number `J` of doublings. -/
private theorem three_rpow_lt {a : ℝ} (ha : 0 ≤ a) : (3 : ℝ) ^ (2 * a) < 2 ^ (⌈4 * a⌉₊ + 1) := by
  have h1 : 4 * a ≤ ⌈4 * a⌉₊ := Nat.le_ceil _
  calc (3 : ℝ) ^ (2 * a) < (4 : ℝ) ^ (2 * a + 1 / 2) := by
        rw [Real.rpow_add (by norm_num)]
        have h2 : (3 : ℝ) ^ (2 * a) ≤ (4 : ℝ) ^ (2 * a) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
        have h3 : (1 : ℝ) < (4 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
        exact h2.trans_lt (lt_mul_of_one_lt_right (by positivity) h3)
    _ = (2 : ℝ) ^ (4 * a + 1) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 1
        norm_num
        ring
    _ ≤ (2 : ℝ) ^ ((⌈4 * a⌉₊ + 1 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        linarith
    _ = _ := Real.rpow_natCast _ _

/-- The numbers of the offsets. -/
private theorem offset_numbers {d L : ℕ} {W V Nn X : ℝ} {g : ℤ} (hW : 82 ≤ W) (hWV : W ≤ V) (hNn : 0 ≤ Nn) (hN : 2 * Nn + 1 ≤ W) (h2 : V ^ (2 * d + 1) ≤ X)
    (h3 : V ^ 2 ≤ (3 : ℝ) ^ (1 * (L : ℝ))) (hg : (3 : ℝ) ^ ((L : ℤ) - g) ≤ V) :
    4 * ((2 * Nn + 1) ^ d * 82 ^ d) ≤ X ∧ Nn ≤ (3 : ℝ) ^ g := by
  have hW0 : 0 ≤ W := by linarith
  have hV0 : 0 < V := by linarith
  constructor
  · calc _ ≤ W * (W ^ d * W ^ d) := by gcongr; linarith
      _ = W ^ (2 * d + 1) := by ring
      _ ≤ V ^ (2 * d + 1) := by gcongr
      _ ≤ _ := h2
  · have h1 : Nn * V ≤ (3 : ℝ) ^ (L : ℤ) := by
      rw [one_mul, Real.rpow_natCast] at h3
      rw [zpow_natCast]
      refine le_trans ?_ h3
      rw [sq]
      gcongr
      linarith
    have h4 : (3 : ℝ) ^ (L : ℤ) ≤ V * (3 : ℝ) ^ g := by
      calc _ = (3 : ℝ) ^ ((L : ℤ) - g) * (3 : ℝ) ^ g := by rw [← zpow_add₀ three_ne_zero, sub_add_cancel]
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right ((h1.trans h4).trans_eq (mul_comm _ _)) hV0

/-- **The numbers of the tests.** -/
theorem exists_numbers {d : ℕ} (hd : 1 ≤ d) {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (N₂ B K₃ K : ℕ) {Δ : ℕ} (b₀ : ℕ) (hΔ : 4 ≤ Δ)
    {x θ δ : ℝ} (hx : x ≤ 1 / (8 * Δ)) (hθ : 0 < θ) (hδ : 0 < δ) : ∃ (W V : ℕ → ℝ) (N' J : ℕ → ℕ), ∀ᶠ m : ℕ in atTop,
      (3 ≤ W m ∧ W m ≤ V m ∧ (d : ℝ) ≤ W m ∧ ((B * m : ℕ) : ℝ) + 1 ≤ W m ∧ 8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d ≤ W m ∧
        6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) ≤ W m) ∧
      (C₁ * ((m : ℝ) + 1) ^ 12 ≤ W m ∧ C₂ * ((m : ℝ) + 1) ^ N₂ ≤ W m ∧ C₃ * ((m : ℝ) + 1) ^ (7 * d + 8) ≤ W m) ∧
      ((3 : ℝ) ^ ((parentDepth m : ℤ) - (boxScale d m - prepDepth m - childScale m)) ≤ V m ∧
        W m ^ K₃ * (3 : ℝ) ^ (x * ((prepDepth m : ℤ) : ℝ)) * (2 * d * (3 : ℝ) ^ (-lowS (prepDepth m)) + (1 / 3) ^ lowT Δ (prepDepth m)) ≤ 1 / 25 ∧
        V m ^ K ≤ (3 : ℝ) ^ (θ * parentDepth m)) ∧
      (4 * ((2 * N' m + 1) ^ d * 82 ^ d : ℝ) ≤ (3 : ℝ) ^ (θ * parentDepth m) ∧ (3 : ℝ) ^ (2 * δ * parentDepth m) < 2 ^ J m ∧ 40 * J m ≤ N' m ∧
        N' m * (3 : ℝ) ^ childScale m ≤ (3 : ℝ) ^ (boxScale d m - prepDepth m)) ∧
      (2 * (b₀ : ℤ) + 20 ≤ prepDepth m ∧ 0 < lowT Δ (prepDepth m) ∧ childScale m + 5 ≤ boxScale d m - prepDepth m) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDd : (0 : ℝ) ≤ 8 * (162000 * d) ^ d := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₁ + C₂ + C₃ + (82 + 320 * δ + 161) + d + (B + 1) + 8 * (162000 * d) ^ d + 162000 * d := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 12 + N₂ + (7 * d + 8) := ⟨_, rfl⟩
  refine ⟨fun m ↦ A * ((m : ℝ) + 1) ^ N, fun m ↦ A * ((m : ℝ) + 1) ^ N * 3 ^ prepDepth m, fun m ↦ 40 * (⌈4 * (δ * parentDepth m)⌉₊ + 1),
    fun m ↦ ⌈4 * (δ * parentDepth m)⌉₊ + 1, ?_⟩
  filter_upwards [eventually_loss_le hA1 N K hθ, eventually_loss_le hA1 N (2 * d + 1) hθ, eventually_loss_le hA1 N 2 one_pos,
    eventually_discard_le hA1 d N K₃ hΔ hx, eventually_childScale_add_le d hd 5, tendsto_prepDepth.eventually_ge_atTop (2 * b₀ + 20 + 4 * Δ)]
    with m l1 l2 l3 l4 l5 l6
  have hy1 : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hAW : A ≤ A * ((m : ℝ) + 1) ^ N := le_mul_of_one_le_right hA0 (one_le_pow₀ hy1)
  have h3k : (1 : ℝ) ≤ 3 ^ prepDepth m := one_le_pow₀ (by norm_num)
  have hWV : A * ((m : ℝ) + 1) ^ N ≤ A * ((m : ℝ) + 1) ^ N * 3 ^ prepDepth m := le_mul_of_one_le_right (by linarith) h3k
  obtain ⟨hv1, hv2⟩ := volume_numbers hd m
  have hle (C : ℝ) (n : ℕ) (hC : C ≤ A) (hn : n ≤ N) : C * ((m : ℝ) + 1) ^ n ≤ A * ((m : ℝ) + 1) ^ N := mul_pow_le hy1 hA0 hC hn
  have hW1 (C : ℝ) (hC : C ≤ A) : C * ((m : ℝ) + 1) ≤ A * ((m : ℝ) + 1) ^ N := by simpa using hle C 1 hC (by omega)
  have hv3 := hv2.trans (hle _ 7 (by linarith) (by omega))
  have hgap : (3 : ℝ) ^ ((parentDepth m : ℤ) - (boxScale d m - prepDepth m - childScale m)) ≤ A * ((m : ℝ) + 1) ^ N * 3 ^ prepDepth m := by
    rw [show (parentDepth m : ℤ) - (boxScale d m - prepDepth m - childScale m) = -(m : ℤ) - boxScale d m + prepDepth m by unfold childScale; ring,
      zpow_add₀ three_ne_zero, zpow_natCast]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hv3) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hLm : (parentDepth m : ℝ) ≤ m := by exact_mod_cast parentDepth_le m
  have hδL : 0 ≤ δ * parentDepth m := by positivity
  have hN' : 2 * ((40 * (⌈4 * (δ * parentDepth m)⌉₊ + 1) : ℕ) : ℝ) + 1 ≤ A * ((m : ℝ) + 1) ^ N := by
    refine le_trans ?_ (hW1 (320 * δ + 161) (by linarith))
    have h1 : δ * parentDepth m ≤ δ * m := by gcongr
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 4 * (δ * parentDepth m) by positivity)
    push_cast
    nlinarith
  have hoff := offset_numbers (by linarith) hWV (Nat.cast_nonneg _) hN' l2 l3 hgap
  refine ⟨⟨by linarith, hWV, by linarith, ?_, hv1.trans (hle _ _ (by linarith) (by omega)), hv3⟩, ⟨hle _ _ (by linarith) (by omega),
    hle _ _ (by linarith) (by omega), hle _ _ (by linarith) (by omega)⟩, ⟨hgap, l4, l1⟩, ⟨hoff.1, ?_, le_rfl, ?_⟩, ⟨by omega, ?_, l5⟩⟩
  · refine le_trans ?_ (hW1 (B + 1) (by linarith))
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [mul_assoc 2 δ]
    exact three_rpow_lt hδL
  · calc _ ≤ (3 : ℝ) ^ (boxScale d m - prepDepth m - childScale m) * (3 : ℝ) ^ childScale m := mul_le_mul_of_nonneg_right hoff.2 (by positivity)
      _ = _ := by rw [← zpow_add₀ three_ne_zero, sub_add_cancel]
  · refine Nat.div_pos ?_ (by omega)
    omega

end ScalarMultifractal.Levels.OneParent
