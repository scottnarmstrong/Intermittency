module

public import Mathlib.Data.EReal.Inv

/-! # The terminal order and the least local dimension, for one realization

`sections/12-order.tex:579-585` (Steps A3 and A4 of the proof of Corollary 3.20): the consequences
of two bounds of `ρ = 1 - s(ξ)`, in `EReal`.
-/

public section

open Set

namespace QuenchedIntermittency

/-- An upper bound of `s` bounds `1 - s` from below. -/
theorem le_one_sub_of_le_one_sub {s : EReal} {b : ℝ} (h : s ≤ ((1 - b : ℝ) : EReal)) :
    (b : EReal) ≤ 1 - s := by
  have h' := EReal.sub_le_sub (le_refl ((1 : ℝ) : EReal)) h
  rwa [← EReal.coe_sub, sub_sub_cancel] at h'

/-- Step A3 (`12-order.tex:579`): if `lo ≤ 1 - s ≤ hi` and the least dimension lies between
`D - 2 + 2s` and `D - 2 lo`, then its distance to `D` lies in `[2 lo, 2 hi]`. -/
theorem localDim_deficit_mem {dmin s : EReal} {D lo hi : ℝ} (hs : 1 - s ≤ (hi : EReal))
    (h₁ : ((D - 2 : ℝ) : EReal) + 2 * s ≤ dmin) (h₂ : dmin ≤ ((D - 2 * lo : ℝ) : EReal)) :
    ((2 * lo : ℝ) : EReal) ≤ (D : EReal) - dmin ∧ (D : EReal) - dmin ≤ ((2 * hi : ℝ) : EReal) := by
  constructor
  · have h := EReal.sub_le_sub (le_refl (D : EReal)) h₂
    rwa [← EReal.coe_sub, sub_sub_cancel] at h
  · have hs' : ((1 - hi : ℝ) : EReal) ≤ s := by
      induction s with
      | bot =>
        rw [← EReal.coe_one, EReal.coe_sub_bot] at hs
        exact absurd hs (not_le.2 (EReal.coe_lt_top _))
      | top => exact le_top
      | coe s =>
        rw [← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hs
        exact EReal.coe_le_coe_iff.2 (by linarith only [hs])
    have h := (add_le_add_right (mul_le_mul_of_nonneg_left hs' (by norm_num : (0 : EReal) ≤ 2))
      ((D - 2 : ℝ) : EReal)).trans h₁
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, ← EReal.coe_add,
      show D - 2 + 2 * (1 - hi) = D - 2 * hi by ring] at h
    have h' := EReal.sub_le_sub (le_refl (D : EReal)) h
    rwa [← EReal.coe_sub, sub_sub_cancel] at h'

/-- Step A4 (`12-order.tex:581-585`): `f p / p` is nondecreasing on `[2, K]`, at most `lo` at `r₋`
and above `hi` at `r₊`, and `lo ≤ ρ ≤ hi`; then the first order `r ≥ 2` with `rρ < A(r)` lies in
`[r₋, r₊]`. -/
theorem sInf_terminal_order_mem {ρ : EReal} {A : ℝ → EReal} {f : ℝ → ℝ} {lo hi rm rp K : ℝ}
    (hlo : (lo : EReal) ≤ ρ) (hhi : ρ ≤ (hi : EReal)) (hrm : rm ∈ Icc 2 K) (hrp : rp ∈ Icc 2 K)
    (hA : ∀ r ∈ Icc 2 K, A r = (f r : EReal)) (hmono : MonotoneOn (fun r ↦ f r / r) (Icc 2 K))
    (hm : f rm / rm ≤ lo) (hp : hi < f rp / rp) :
    sInf {r : ℝ | 2 ≤ r ∧ (r : EReal) * ρ < A r} ∈ Icc rm rp := by
  have hmem : rp ∈ {r : ℝ | 2 ≤ r ∧ (r : EReal) * ρ < A r} := by
    have h₀ : 0 < rp := two_pos.trans_le hrp.1
    refine ⟨hrp.1, (mul_le_mul_of_nonneg_left hhi (EReal.coe_nonneg.2 h₀.le)).trans_lt ?_⟩
    rw [hA rp hrp, ← EReal.coe_mul, EReal.coe_lt_coe_iff, mul_comm]
    exact (lt_div_iff₀ h₀).1 hp
  refine ⟨le_csInf ⟨rp, hmem⟩ fun r hr ↦ ?_, csInf_le ⟨2, fun s hs ↦ hs.1⟩ hmem⟩
  by_contra! h
  have h₀ : 0 < r := two_pos.trans_le hr.1
  have hrK : r ∈ Icc 2 K := ⟨hr.1, h.le.trans hrm.2⟩
  have hlt := (mul_le_mul_of_nonneg_left hlo (EReal.coe_nonneg.2 h₀.le)).trans_lt hr.2
  rw [hA r hrK, ← EReal.coe_mul, EReal.coe_lt_coe_iff, mul_comm] at hlt
  exact absurd ((hmono hrK hrm h.le).trans hm) (not_le.2 ((lt_div_iff₀ h₀).2 hlt))

end QuenchedIntermittency
