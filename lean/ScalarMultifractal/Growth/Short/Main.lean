module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Exponents.Conventions.Step.Seq
import IntermittentField.Ext.Scale.FaceGe
import ScalarMultifractal.Growth.Short.Step
import ScalarMultifractal.OrderOne.Validity.FaceBound
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# The short growth of the inviscid structure function, from the order one

The last assertion of Lemma 6.4(a) of *The multifractal structure* (`sections/06-pressure.tex:82`):
`𝒮⁰_s(k + i) ≤ C_γ 3^{ξ̄_s i} 𝒮⁰_s(k)`, `ξ̄_s = γ A_d(s) (1 + C/h)`, for all orders of an interval `[p₁, P₁]`,
`p₁ ≥ 1`, with one constant `C_γ`. From the depth `2 + J₀ h` on the block step is iterated, and the last partial block
costs a factor by monotonicity in the depth. At smaller depths the face bound and `𝒮⁰_s ≥ (3/4)^s` bound the ratio.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Growth

/-- `2 γ A_d(s) (1 + r) < s` for `1 ≤ s ≤ P`, `0 ≤ r ≤ 1` and `4 γ (P + d) ≤ 1`. -/
private theorem two_mul_exponent_lt {d : ℕ} {γ s P r : ℝ} (hγ : 0 < γ) (hs : 1 ≤ s) (hsP : s ≤ P)
    (hr0 : 0 ≤ r) (hr : r ≤ 1) (hP : 4 * γ * (P + d) ≤ 1) : 2 * (γ * growthExponent d s * (1 + r)) < s := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : 0 < s := by linarith only [hs]
  have hP0 : 0 < P := hs0.trans_le hsP
  have hA : growthExponent d s ≤ s * (P + d) / 4 := by
    unfold growthExponent
    exact div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith only [hd])
  have hA0 : 0 ≤ growthExponent d s := by unfold growthExponent; positivity
  calc 2 * (γ * growthExponent d s * (1 + r)) ≤ 2 * (γ * (s * (P + d) / 4) * 2) := by
        gcongr
        linarith only [hr]
    _ = s * (4 * γ * (P + d)) / 4 := by ring
    _ ≤ s * 1 / 4 := by gcongr
    _ < s := by linarith only [hs]

/-- The growth over one block in base `3`: the error `D s² γ` is absorbed by `ξ̄_s h - γ A_d(s) h`. -/
private theorem exp_block_le {d : ℕ} {γ s D h : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) (hD : 0 < D) (hh : 0 < h) :
    Real.exp (growthExponent d s * (γ * h * Real.log 3) + D * s ^ 2 * γ) ≤
      (3 : ℝ) ^ (γ * growthExponent d s * (1 + 2 * ((d : ℝ) + 2) * D / h) * h) := by
  have hA : s ^ 2 ≤ 2 * ((d : ℝ) + 2) * growthExponent d s := by
    rw [growthExponent, mul_div_cancel₀ _ (by positivity)]
    linarith only [mul_nonneg hs (Nat.cast_nonneg (α := ℝ) d)]
  have hlog : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left hA (mul_nonneg hD.le hγ.le)
  have h2 := mul_le_mul_of_nonneg_left hlog
    ((mul_nonneg (mul_nonneg hD.le hγ.le) (sq_nonneg s)).trans h1)
  have h3 : Real.log 3 * (γ * growthExponent d s * (1 + 2 * ((d : ℝ) + 2) * D / h) * h) =
      growthExponent d s * (γ * h * Real.log 3) +
        D * γ * (2 * ((d : ℝ) + 2) * growthExponent d s) * Real.log 3 := by
    field_simp
  rw [h3]
  linarith only [h1, h2]

/-- **Lemma 6.4(a), the short growth.** `C` and `γ₀` depend on the data and the interval of orders, `C_γ` also on `γ`;
`ξ̄_s = γ A_d(s) (1 + C/h)`, `h = blockLength κ γ`, satisfies `2 ξ̄_s < s`. -/
theorem exists_inviscidStructureFn_short_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (p1 P1 : ℝ) (hp1 : 1 ≤ p1)
    (hP1 : p1 ≤ P1) :
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      (∀ s ∈ Set.Icc p1 P1, 2 * (γ * growthExponent d s * (1 + C / blockLength κ γ)) < s) ∧
      ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s ∈ Set.Icc p1 P1, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ∀ (k : ℤ) (hk : 2 ≤ k) (i : ℕ),
            inviscidStructureFn M e' s (k + i) (by omega) ≤
              ENNReal.ofReal (Cγ * (3 : ℝ) ^ (γ * growthExponent d s * (1 + C / blockLength κ γ) * i)) *
                inviscidStructureFn M e' s k hk := by
  have hP : 0 < P1 := by linarith only [hp1, hP1]
  obtain ⟨J₀, c, D, γ₁, hc, hD, hγ₁, HS⟩ := exists_log_inviscidStructureFn_block_le d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, HM⟩ := exconv_inviscidStructureFn_mono_of_one_le d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HF⟩ := scale_face d hd cstar hcstar
  obtain ⟨F, hF, γ₄, hγ₄, HB⟩ := OrderOne.Validity.exists_inviscidStructureFn_face_bound d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, -, HT⟩ := exconv_blockLength_threshold hκ.1 (max 1 (2 * ((d : ℝ) + 2) * D))
    (c := (P1 / c) ^ (-2 : ℝ)) (by positivity)
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (min γ₅ γ₆) (1 / (4 * (P1 + d)))), 2 * ((d : ℝ) + 2) * D,
    by positivity, by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇⟩ := hle
  obtain ⟨hhC, hγh⟩ := HT γ hγ h₆
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := (le_max_left _ _).trans hhC
  have hh0 : (0 : ℝ) < blockLength κ γ := by linarith only [hh1]
  have hξ : ∀ s ∈ Set.Icc p1 P1,
      2 * (γ * growthExponent d s * (1 + 2 * ((d : ℝ) + 2) * D / blockLength κ γ)) < s := fun s hs ↦ by
    refine two_mul_exponent_lt hγ (hp1.trans hs.1) hs.2 (by positivity)
      ((div_le_one hh0).2 ((le_max_right _ _).trans hhC)) ?_
    rw [le_div_iff₀ (by positivity)] at h₇
    linarith only [h₇]
  refine ⟨hξ, ?_⟩
  -- the range of the block step contains `[1, P₁]`
  have hPc : P1 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hγh (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul (by positivity), show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one,
      div_le_iff₀' hc] at h
    exact h
  obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ blockLength κ γ by exact_mod_cast hh0.le)
  rw [hh, Int.cast_natCast] at hh0 hξ ⊢
  set K : ℕ := J₀ * h with hK
  set B : ℝ := max 1 (F * (3 : ℝ) ^ (2 + (K : ℤ))) ^ P1 with hB
  set lo : ℝ := (3 / 4 : ℝ) ^ P1 with hlo
  have hlo0 : 0 < lo := by positivity
  refine ⟨(3 : ℝ) ^ (P1 * h) * max 1 (B / lo), by positivity, fun M hM hrot s hs e' he k hk i ↦ ?_⟩
  have hs1 : 1 ≤ s := hp1.trans hs.1
  have hs0 : 0 < s := by linarith only [hs1]
  have hfin := fun (N : ℤ) (hN : 2 ≤ N) ↦ ((HV γ hγ h₅ M hM hrot e' he s hs0).2 N hN).2
  let U : ℕ → ℝ := fun g ↦ (inviscidStructureFn M e' s (2 + (g : ℤ)) (by omega)).toReal
  have hU0 (g : ℕ) : 0 < U g := ENNReal.toReal_pos (hfin _ _).1.ne' (hfin _ _).2.ne
  have hU {N : ℤ} (hN : 2 ≤ N) (g : ℕ) (hg : N = 2 + (g : ℤ)) :
      inviscidStructureFn M e' s N hN = ENNReal.ofReal (U g) := by
    subst hg
    exact (ENNReal.ofReal_toReal (hfin _ _).2.ne).symm
  have hmono : Monotone U := monotone_nat_of_le_succ fun g ↦ by
    have := HM γ hγ h₂ M hM hrot e' he s hs1 (2 + (g : ℤ)) (by omega)
    rw [hU _ g rfl, hU _ (g + 1) (by push_cast; ring)] at this
    exact (ENNReal.ofReal_le_ofReal_iff (hU0 _).le).1 this
  have hlow (g : ℕ) : lo ≤ U g := by
    have := (HF γ hγ h₃ M hM hrot e' he s hs1).2 (2 + (g : ℤ)) (by omega)
    rw [hU _ g rfl, ENNReal.ofReal_le_ofReal_iff (hU0 _).le] at this
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs.2).trans this
  have hup : U K ≤ B := by
    have := ((HB γ hγ h₄ M hM hrot e' he (2 + (K : ℤ)) (by omega)).2 s hs0).1
    rw [hU _ K rfl, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this.trans ((Real.rpow_le_rpow (by positivity) (le_max_right _ _) hs0.le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hs.2))
  set ξ : ℝ := γ * growthExponent d s * (1 + 2 * ((d : ℝ) + 2) * D / h) with hξd
  have hξ0 : 0 ≤ ξ := by
    have : 0 ≤ growthExponent d s := by unfold growthExponent; positivity
    positivity
  have hstep (g : ℕ) (hg : K ≤ g) : U (g + h) ≤ (3 : ℝ) ^ (ξ * h) * U g := by
    have := HS γ hγ h₁ M hM hrot s hs1 (hs.2.trans hPc) e' he (2 + (g : ℤ)) (by omega) (by omega)
      (by rw [hh]; have : (J₀ * h : ℤ) ≤ g := by exact_mod_cast hg
          linarith only [this])
    rw [hU _ g rfl, hU _ (g + h) (by rw [hh]; push_cast; ring), ENNReal.toReal_ofReal (hU0 _).le,
      ENNReal.toReal_ofReal (hU0 _).le, hh, Int.cast_natCast, Real.log_le_iff_le_exp (hU0 _),
      Real.exp_add, Real.exp_log (hU0 _), mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (exp_block_le hγ hs0.le hD hh0) (hU0 _).le)
  have hseq := exconv_short_seq U hmono (by exact_mod_cast hh0) hξ0 hstep hlo0 hlow hup (k - 2).toNat i
  rw [hU hk (k - 2).toNat (by omega), hU _ ((k - 2).toNat + i) (by push_cast; omega),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hseq.trans ?_)
  have hξP : ξ ≤ P1 := by linarith only [hξ s hs, hs.2, hξ0]
  have := (hU0 (k - 2).toNat).le
  gcongr
  norm_num

end ScalarMultifractal.Growth
