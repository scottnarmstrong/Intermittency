module

public import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
import Mathlib.Data.Int.DivMod

/-! # Exact residue class sizes in the centered grids -/

public section

namespace SpontaneousStochasticity.LocalBlock

private theorem localBlock_colorIndex_mem {N K : ℕ} {q : ℤ} (hq : 0 < q)
    (hNK : 2 * (N : ℤ) + 1 = q * (K : ℤ)) (r : ℤ) (i : Fin K) :
    let a := -(N : ℤ) + ((r + (N : ℤ)) % q) + q * (i : ℕ)
    (-(N : ℤ) ≤ a ∧ a ≤ (N : ℤ)) ∧ a % q = r % q := by
  intro a
  let s := (r + (N : ℤ)) % q
  have hs₀ : 0 ≤ s := Int.emod_nonneg _ hq.ne'
  have hs₁ : s < q := Int.emod_lt_of_pos _ hq
  have hi : (i : ℕ) + 1 ≤ K := by omega
  have hiZ : ((i : ℕ) : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hi
  have hqI := mul_le_mul_of_nonneg_left hiZ hq.le
  rw [mul_add, mul_one, ← hNK] at hqI
  have hq₀ : 0 ≤ q * ((i : ℕ) : ℤ) := by positivity
  have ha : a = -(N : ℤ) + s + q * (i : ℕ) := rfl
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have he : (a + (N : ℤ)) % q = (r + (N : ℤ)) % q := by
    rw [show a + (N : ℤ) = s + q * (i : ℕ) by omega, Int.add_mul_emod_self_left]
    exact Int.emod_emod _ _
  have hev := (Int.emod_sub_cancel_right (m := a + (N : ℤ)) (k := r + (N : ℤ))
    (n := q) (N : ℤ)).2 he
  simpa only [add_sub_cancel_right] using hev

private theorem localBlock_colorIndex_exists {N K : ℕ} {q : ℤ} (hq : 0 < q)
    (hNK : 2 * (N : ℤ) + 1 = q * (K : ℤ)) {a r : ℤ}
    (ha : -(N : ℤ) ≤ a ∧ a ≤ (N : ℤ)) (hr : a % q = r % q) :
    ∃ i : Fin K, a = -(N : ℤ) + ((r + (N : ℤ)) % q) + q * (i : ℕ) := by
  let b := a + (N : ℤ)
  let s := (r + (N : ℤ)) % q
  let j := b / q
  have hb₀ : 0 ≤ b := by dsimp [b]; omega
  have hb₁ : b < q * (K : ℤ) := by rw [← hNK]; dsimp [b]; omega
  have hs₀ : 0 ≤ s := Int.emod_nonneg _ hq.ne'
  have hs : b % q = s := by
    dsimp [b, s]
    rw [Int.add_emod, hr, ← Int.add_emod]
  have hsum : q * j + s = b := by
    rw [← hs]
    exact Int.mul_ediv_add_emod b q
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hb₀ hq.le
  have hj₁ : j < (K : ℤ) := by
    apply lt_of_mul_lt_mul_left _ hq.le
    exact (le_add_of_nonneg_right hs₀ : q * j ≤ q * j + s).trans_lt (hsum ▸ hb₁)
  have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
  have hjnat : j.toNat < K := by exact_mod_cast (hcast.symm ▸ hj₁)
  refine ⟨⟨j.toNat, hjnat⟩, ?_⟩
  change a = -(N : ℤ) + s + q * (j.toNat : ℤ)
  rw [hcast]
  dsimp only [b] at hsum
  omega

/-- If the centered grid side count is the product of the color period
and K, every residue color contains exactly K^d indices. This gives
the counts in sections/05-contraction.tex:488,545. -/
theorem localBlock_card_color {d N K : ℕ} {q : ℤ} (hq : 0 < q)
    (hNK : 2 * (N : ℤ) + 1 = q * (K : ℤ)) (r : Fin d → ℤ)
    (hr : ∀ i, r i % q = r i) :
    ((localBlock_parentGrid d N).filter (fun a => ∀ i, a i % q = r i)).card = K ^ d := by
  classical
  let S := (localBlock_parentGrid d N).filter (fun a => ∀ i, a i % q = r i)
  let f (u : Fin d → Fin K) (i : Fin d) : ℤ :=
    -(N : ℤ) + ((r i + (N : ℤ)) % q) + q * (u i : ℕ)
  have hf (u : Fin d → Fin K) : f u ∈ S := by
    have hu (i : Fin d) := localBlock_colorIndex_mem hq hNK (r i) (u i)
    unfold S
    apply Finset.mem_filter.mpr
    constructor
    · rw [localBlock_parentGrid, Finset.mem_Icc]
      exact ⟨fun i => (hu i).1.1, fun i => (hu i).1.2⟩
    · intro i
      exact (hu i).2.trans (hr i)
  let F : (Fin d → Fin K) → S := fun u => ⟨f u, hf u⟩
  have hinj : Function.Injective F := by
    intro u v he
    have hv := congrArg Subtype.val he
    funext i
    have hi := congrFun hv i
    change -(N : ℤ) + ((r i + (N : ℤ)) % q) + q * (u i : ℕ) =
      -(N : ℤ) + ((r i + (N : ℤ)) % q) + q * (v i : ℕ) at hi
    have hmul := add_left_cancel hi
    have hval := mul_left_cancel₀ hq.ne' hmul
    exact Fin.ext (by exact_mod_cast hval)
  have hsurj : Function.Surjective F := by
    intro a
    have ha := Finset.mem_filter.mp a.2
    have ha' := ha.1
    rw [localBlock_parentGrid, Finset.mem_Icc] at ha'
    have hcoord (i : Fin d) : ∃ k : Fin K, a.1 i =
        -(N : ℤ) + ((r i + (N : ℤ)) % q) + q * (k : ℕ) :=
      localBlock_colorIndex_exists hq hNK ⟨ha'.1 i, ha'.2 i⟩ ((ha.2 i).trans (hr i).symm)
    choose u hu using hcoord
    exact ⟨u, Subtype.ext (funext fun i => (hu i).symm)⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard.symm

end SpontaneousStochasticity.LocalBlock
