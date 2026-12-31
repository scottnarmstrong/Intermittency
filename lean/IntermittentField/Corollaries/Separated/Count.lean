module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Inviscid.Cells.Structure

/-! # The ordered pairs of cells with separated centres (Corollary 3.7(c), `06:127`)

`sepPairs d n₁ n₂ α p` is the set of the ordered pairs of cells of `𝒞_{n₂}(P)`, `P = 3^{n₁}p + □_{n₁}`,
whose centres are at distance at least `α 3^{n₁}`. It is finite, and has at least `1/25` of the `3^{2d(n₁-n₂)}`
ordered pairs of cells of `𝒞_{n₂}(P)` (the paper's `1/9` is sharper than needed). -/

public section

open AnomalousScaling Homogenization

namespace IntermittentField.Corollaries.Separated

variable {d : ℕ}

/-- The ordered pairs `(Q, Q')` of cells of `𝒞_{n₂}(P)` with `|y - y'|_∞ ≥ α 3^{n₁}`
(the set `Pairs` of `tendsto_cells_separated`). -/
@[expose] def sepPairs (d : ℕ) (n₁ n₂ : ℤ) (α : ℝ) (p : Fin d → ℤ) :
    Set ((Fin d → ℤ) × (Fin d → ℤ)) :=
  {c | c.1 - (3 : ℤ) ^ (n₁ - n₂).toNat • p ∈ cellIndex d n₂ n₁ ∧
    c.2 - (3 : ℤ) ^ (n₁ - n₂).toNat • p ∈ cellIndex d n₂ n₁ ∧
    α * (3 : ℝ) ^ n₁ ≤ ‖latticePt n₂ c.1 - latticePt n₂ c.2‖}

private theorem mem_cellIndex_iff {n k : ℤ} (hn : n ≤ k) {z : Fin d → ℤ} :
    z ∈ cellIndex d n k ↔ ∀ i, |2 * z i| < (3 : ℤ) ^ (k - n).toNat := by
  rw [ivcells_mem_cellIndex, gndesc_mem_cube_iff]
  have hn3 : (0 : ℝ) < 3 ^ n := by positivity
  have hscale : (3 : ℝ) ^ k = 3 ^ n * 3 ^ (k - n).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hn), ← zpow_add₀ (by norm_num)]
    simp
  refine forall_congr' fun i ↦ ?_
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, abs_mul,
    abs_of_pos hn3, hscale]
  rw [show (3 : ℝ) ^ n * 3 ^ (k - n).toNat / 2 = 3 ^ n * (3 ^ (k - n).toNat / 2) by ring,
    mul_lt_mul_iff_right₀ hn3, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [abs_two]
  constructor <;> intro h <;> linarith

/-- The set of pairs is finite. -/
theorem sepPairs_finite {n₁ n₂ : ℤ} (hn : n₂ ≤ n₁) (α : ℝ) (p : Fin d → ℤ) : (sepPairs d n₁ n₂ α p).Finite := by
  have hf : (cellIndex d n₂ n₁).Finite := finite_cellIndex_of_le hn
  refine ((hf.prod hf).image fun e ↦ (e.1 + (3 : ℤ) ^ (n₁ - n₂).toNat • p,
    e.2 + (3 : ℤ) ^ (n₁ - n₂).toNat • p)).subset fun c hc ↦ ⟨(c.1 - _, c.2 - _), ⟨hc.1, hc.2.1⟩, ?_⟩
  simp

/-- A `1/25` of the ordered pairs of cells of `𝒞_{n₂}(P)` have separated centres: boxes of corners
(with `h = (3^{n₁-n₂} - 1)/2` and `t = h/2 + 1`, the first coordinates of the two cells lie in `[-h, -t]`
and `[t, h]`, so differ by at least `2t > α 3^{n₁-n₂}`). -/
theorem sepPairs_card [NeZero d] {n₁ n₂ : ℤ} (hn : n₂ < n₁) {α : ℝ} (hα : α < 1 / 2)
    (p : Fin d → ℤ) :
    (3 ^ (d * (n₁ - n₂).toNat)) ^ 2 ≤ 25 * (sepPairs d n₁ n₂ α p).ncard := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  set K := (n₁ - n₂).toNat with hKdef
  have hK : 1 ≤ K := by omega
  obtain ⟨h, hh⟩ : Odd (3 ^ K) := Odd.pow (by decide)
  have h3 : 3 ≤ 3 ^ K := Nat.le_self_pow (by omega) 3
  have hN : (3 : ℤ) ^ K = 2 * h + 1 := by exact_mod_cast hh
  have hNr : (3 : ℝ) ^ K = 2 * h + 1 := by exact_mod_cast hh
  have hh1 : 1 ≤ h := by omega
  set t := h / 2 + 1 with ht
  let L : Finset (Fin (d' + 1) → ℤ) := Fintype.piFinset fun i ↦
    if i = 0 then Finset.Icc (-(h : ℤ)) (-(t : ℤ)) else Finset.Icc (-(h : ℤ)) h
  let U : Finset (Fin (d' + 1) → ℤ) := Fintype.piFinset fun i ↦
    if i = 0 then Finset.Icc (t : ℤ) h else Finset.Icc (-(h : ℤ)) h
  have hL : L.card = (h + 1 - t) * (2 * h + 1) ^ d' := by
    simp only [L, Fintype.card_piFinset, Fin.prod_univ_succ, Fin.succ_ne_zero, ↓reduceIte,
      Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2 <;> omega
  have hU : U.card = (h + 1 - t) * (2 * h + 1) ^ d' := by
    simp only [U, Fintype.card_piFinset, Fin.prod_univ_succ, Fin.succ_ne_zero, ↓reduceIte,
      Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2 <;> omega
  have hmem : ∀ a ∈ L ∪ U, ∀ i, -(h : ℤ) ≤ a i ∧ a i ≤ h := fun a ha i ↦ by
    rcases Finset.mem_union.1 ha with ha | ha
    · have := (Fintype.mem_piFinset.1 ha) i
      split_ifs at this <;> simp only [Finset.mem_Icc] at this <;> omega
    · have := (Fintype.mem_piFinset.1 ha) i
      split_ifs at this <;> simp only [Finset.mem_Icc] at this <;> omega
  have hinj : Set.InjOn (fun e : (Fin (d' + 1) → ℤ) × (Fin (d' + 1) → ℤ) ↦
      (e.1 + (3 : ℤ) ^ K • p, e.2 + (3 : ℤ) ^ K • p)) ↑(L ×ˢ U) := fun e _ e' _ he ↦ by
    simp only [Prod.mk.injEq, add_left_inj] at he
    exact Prod.ext he.1 he.2
  have hle := Set.ncard_le_ncard_of_injOn (fun e : (Fin (d' + 1) → ℤ) × (Fin (d' + 1) → ℤ) ↦
      (e.1 + (3 : ℤ) ^ K • p, e.2 + (3 : ℤ) ^ K • p)) (t := sepPairs (d' + 1) n₁ n₂ α p) ?_ hinj
    (sepPairs_finite hn.le α p)
  · rw [Set.ncard_coe_finset, Finset.card_product, hL, hU] at hle
    have h5 : 2 * h + 1 ≤ 5 * (h + 1 - t) := by omega
    have h6 : (2 * h + 1) ^ (d' + 1) ≤ 5 * ((h + 1 - t) * (2 * h + 1) ^ d') := by
      calc (2 * h + 1) ^ (d' + 1) = (2 * h + 1) * (2 * h + 1) ^ d' := pow_succ' _ _
        _ ≤ (5 * (h + 1 - t)) * (2 * h + 1) ^ d' := Nat.mul_le_mul_right _ h5
        _ = _ := by ring
    calc (3 ^ ((d' + 1) * K)) ^ 2 = ((2 * h + 1) ^ (d' + 1)) ^ 2 := by
          rw [mul_comm, pow_mul, hh]
      _ ≤ (5 * ((h + 1 - t) * (2 * h + 1) ^ d')) ^ 2 := Nat.pow_le_pow_left h6 2
      _ = 25 * (((h + 1 - t) * (2 * h + 1) ^ d') * ((h + 1 - t) * (2 * h + 1) ^ d')) := by ring
      _ ≤ 25 * (sepPairs (d' + 1) n₁ n₂ α p).ncard := Nat.mul_le_mul_left _ hle
  · intro e he
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 (Finset.mem_coe.1 he)
    have ha' := hmem e.1 (Finset.mem_union_left _ ha)
    have hb' := hmem e.2 (Finset.mem_union_right _ hb)
    have h0a : e.1 0 ≤ -(t : ℤ) := by
      have := (Fintype.mem_piFinset.1 ha) 0
      simp only [↓reduceIte, Finset.mem_Icc] at this
      exact this.2
    have h0b : (t : ℤ) ≤ e.2 0 := by
      have := (Fintype.mem_piFinset.1 hb) 0
      simp only [↓reduceIte, Finset.mem_Icc] at this
      exact this.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [add_sub_cancel_right]
      refine (mem_cellIndex_iff hn.le).2 fun i ↦ ?_
      rw [hN, abs_lt]
      constructor <;> linarith [(ha' i).1, (ha' i).2]
    · dsimp only
      rw [add_sub_cancel_right]
      refine (mem_cellIndex_iff hn.le).2 fun i ↦ ?_
      rw [hN, abs_lt]
      constructor <;> linarith [(hb' i).1, (hb' i).2]
    · have hscale : (3 : ℝ) ^ n₁ = 3 ^ n₂ * 3 ^ K := by
        rw [← zpow_natCast, hKdef, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
        simp
      have hn2 : (0 : ℝ) < 3 ^ n₂ := by positivity
      have hcoord : (latticePt n₂ (e.1 + (3 : ℤ) ^ K • p) - latticePt n₂ (e.2 + (3 : ℤ) ^ K • p)) 0 =
          3 ^ n₂ * ((e.1 0 : ℝ) - e.2 0) := by
        simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
        push_cast
        ring
      refine le_trans ?_ ((le_of_eq (by rw [Real.norm_eq_abs, hcoord])).trans
        (norm_le_pi_norm (latticePt n₂ (e.1 + (3 : ℤ) ^ K • p) -
          latticePt n₂ (e.2 + (3 : ℤ) ^ K • p)) 0))
      have h2t : ((e.1 0 : ℤ) : ℝ) - e.2 0 ≤ -(2 * t : ℝ) := by
        have : (e.1 0 : ℝ) ≤ -(t : ℝ) := by exact_mod_cast h0a
        have h' : (t : ℝ) ≤ e.2 0 := by exact_mod_cast h0b
        linarith
      rw [abs_mul, abs_of_pos hn2, hscale, hNr]
      have habs : 2 * (t : ℝ) ≤ |(e.1 0 : ℝ) - e.2 0| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      have hth : (h : ℝ) + 1 ≤ 2 * t := by
        have : h + 1 ≤ 2 * t := by omega
        exact_mod_cast this
      calc α * (3 ^ n₂ * (2 * h + 1)) = 3 ^ n₂ * (α * (2 * h + 1)) := by ring
        _ ≤ 3 ^ n₂ * |(e.1 0 : ℝ) - e.2 0| := by
          refine mul_le_mul_of_nonneg_left ?_ hn2.le
          have : (0 : ℝ) < 2 * h + 1 := by positivity
          nlinarith

end IntermittentField.Corollaries.Separated
