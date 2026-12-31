module

public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Proof.Induction.Numerical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summation of the residue induction for a function of scale

AZ, `sections/14-increments.tex:277`: the first scales, the conclusion of Lemma 14.13 and the
additivity of `τ` bound `log 𝒟(l) - A_d(p) τ_{L₀}(l - L₀)` at every scale.
-/

public section

open scoped ENNReal

namespace AnomalousScaling

/-- The displayed bound of AZ `14-increments.tex:278-280` for a function `D` of scale which
satisfies the first-scale bounds and the conclusion of Lemma 14.13 on every residue. -/
theorem increment_log_sub_tau_le {d : ℕ} {cstar γ ν p K K' : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hν : 0 < ν)
    (hp : 0 ≤ p) (hK' : 0 ≤ K') {n H : ℤ} (hh : 0 < H)
    (D : {l : ℤ // n + 2 ≤ l} → ℝ≥0∞) {J₀ : ℕ} (hJ₀ : 1 ≤ J₀)
    (hbase : |Real.log (D ⟨n + 2, le_rfl⟩).toReal| ≤ K * p * Real.sqrt γ)
    (hinit : ∀ g : ℕ, (g : ℤ) ≤ J₀ * H →
      0 < D ⟨n + 2 + g, by omega⟩ ∧ D ⟨n + 2 + g, by omega⟩ < ⊤ ∧
      |Real.log ((D ⟨n + 2 + g, by omega⟩).toReal / (D ⟨n + 2, le_rfl⟩).toReal) -
        growthExponent d p * tau ν γ cstar (n + 2) g| ≤ K * p * Real.sqrt γ)
    (hind : ∀ res : Fin (H).toNat,
      (∀ b : ℕ, 0 < D ⟨residueScale n (H) res b, residueScale_ge_base n _ res b⟩ ∧
        D ⟨residueScale n (H) res b, residueScale_ge_base n _ res b⟩ < ⊤) ∧
      ∀ b : ℕ, J₀ ≤ b →
        |Real.log ((D ⟨residueScale n (H) res b,
              residueScale_ge_base n _ res b⟩).toReal /
            (D ⟨residueScale n (H) res (J₀ - 1),
              by have h0 := residueScale_ge_base n (H) res (J₀ - 1)
                 rwa [Nat.cast_sub hJ₀, Nat.cast_one] at h0⟩).toReal) -
          growthExponent d p * ∑ a ∈ Finset.Icc J₀ b, tau ν γ cstar
            (residueScale n (H) res (a - 1)) (H).toNat| ≤
          K' * p * Real.sqrt γ + K' * (b - J₀ + 1) * p ^ 2 * γ)
    (g : ℕ) :
    0 < D ⟨n + 2 + g, by omega⟩ ∧ D ⟨n + 2 + g, by omega⟩ < ⊤ ∧
      |Real.log (D ⟨n + 2 + g, by omega⟩).toReal -
        growthExponent d p * tau ν γ cstar (n + 2) g| ≤
        (2 * K + K') * p * Real.sqrt γ + K' / H * p ^ 2 * γ * g := by
  obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le hh.le
  have hhpos : 0 < h := by omega
  let X (a : ℕ) : ℝ≥0∞ := D ⟨n + 2 + a, by omega⟩
  let T (a : ℕ) : ℝ := tau ν γ cstar (n + 2) a
  let A := growthExponent d p
  have hX₀ : D ⟨n + 2, le_rfl⟩ = X 0 := congrArg D (Subtype.ext (by simp))
  rw [hX₀] at hbase
  simp only [hX₀] at hinit
  change ∀ a : ℕ, (a : ℤ) ≤ J₀ * h → 0 < X a ∧ X a < ⊤ ∧
    |Real.log ((X a).toReal / (X 0).toReal) - A * T a| ≤ K * p * Real.sqrt γ at hinit
  change 0 < X g ∧ X g < ⊤ ∧ |Real.log (X g).toReal - A * T g| ≤ _
  have hγ₀ := hγ.1.le
  let r : Fin (h : ℤ).toNat := ⟨g % h, Nat.mod_lt _ hhpos⟩
  let b := g / h
  have hgb : (r : ℕ) + b * h = g := by
    dsimp only [r, b]
    rw [mul_comm]
    exact Nat.mod_add_div g h
  have hscale (a : ℕ) : residueScale n h r a = n + 2 + ((r : ℕ) + a * h : ℕ) := by
    simp only [residueScale, Nat.cast_add, Nat.cast_mul]
    ring
  have hx (a : ℕ) (ha : n + 2 ≤ residueScale n h r a) :
      D ⟨residueScale n h r a, ha⟩ = X ((r : ℕ) + a * h) :=
    congrArg D (Subtype.ext (hscale a))
  obtain ⟨hpos, hsum⟩ := hind r
  simp only [hx, Int.toNat_natCast] at hpos hsum
  have hreal {a : ℕ} (H : 0 < X a ∧ X a < ⊤) : (X a).toReal ≠ 0 :=
    (ENNReal.toReal_pos H.1.ne' H.2.ne).ne'
  have hg := hpos b
  rw [hgb] at hg
  refine ⟨hg.1, hg.2, ?_⟩
  have h0 := hinit 0 (by positivity)
  have hstart (a : ℕ) (ha : (a : ℤ) ≤ J₀ * h) :
      |Real.log (X a).toReal - A * T a| ≤ 2 * K * p * Real.sqrt γ := by
    have H := hinit a ha
    have H' := H.2.2
    rw [Real.log_div (hreal ⟨H.1, H.2.1⟩) (hreal ⟨h0.1, h0.2.1⟩)] at H'
    rw [show Real.log (X a).toReal - A * T a = (Real.log (X a).toReal -
      Real.log (X 0).toReal - A * T a) + Real.log (X 0).toReal by ring]
    exact ((abs_add_le _ _).trans (add_le_add H' hbase)).trans_eq (by ring)
  have hr : (r : ℕ) < h := r.isLt
  have hhead (a : ℕ) (ha : a < J₀) : (((r : ℕ) + a * h : ℕ) : ℤ) ≤ J₀ * h := by
    have : (r : ℕ) + a * h ≤ J₀ * h := calc
      _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right h ha
    exact_mod_cast this
  by_cases hb : b < J₀
  · have H := hstart _ (hhead b hb)
    rw [hgb] at H
    refine H.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    gcongr
    exact le_add_of_nonneg_right hK'
  obtain ⟨k, rfl⟩ : ∃ k, J₀ = k + 1 := ⟨J₀ - 1, by omega⟩
  have hk := hstart _ (hhead k (by omega))
  have H := hsum b (by omega)
  have hkc : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
  simp only [hkc, hx, hgb] at H
  let S : ℕ → ℝ := fun a ↦ T ((r : ℕ) + a * h)
  have htel : ∑ a ∈ Finset.Icc (k + 1) b, tau ν γ cstar (residueScale n h r (a - 1)) h =
      S b - S k := by
    rw [← Proof.residue_sum_increments S (a := k) (b := b) (by omega)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by have := (Finset.mem_Icc.mp ha).1; omega⟩
    have hadd := (tau_properties cstar hcstar γ hγ ν hν).1 (n + 2) ((r : ℕ) + a * h) h
    rw [show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring, hscale]
    dsimp only [S, T]
    rw [show (r : ℕ) + (a + 1) * h = (r : ℕ) + a * h + h by ring, hadd, Nat.add_sub_cancel]
    ring
  rw [htel, Real.log_div (hreal hg) (hreal (hpos k))] at H
  have hSb : S b = T g := by dsimp only [S]; rw [hgb]
  rw [hSb] at H
  have hcount : (b : ℝ) - (k + 1 : ℕ) + 1 ≤ (g : ℝ) / h := by
    have hNat : (b : ℝ) * h ≤ g := by exact_mod_cast (show b * h ≤ g by omega)
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith only [hNat, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) h)]
  have H' := H.trans (add_le_add_right (show _ ≤ K' * ((g : ℝ) / h) * p ^ 2 * γ by gcongr) _)
  rw [show Real.log (X g).toReal - A * T g = (Real.log (X ((r : ℕ) + k * h)).toReal - A * S k) +
    (Real.log (X g).toReal - Real.log (X ((r : ℕ) + k * h)).toReal - A * (T g - S k)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hk H')).trans_eq (by rw [Int.cast_natCast]; ring)

end AnomalousScaling
