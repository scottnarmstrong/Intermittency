module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Root.CountBC.Locality
public import AnomalousScaling.Root.ChainCount.LastBand

/-!
# Marked scales for a specified cutoff

The window chain that specifies a cutoff can be used in the count transfer
by adjoining its scales to the terminal marked scales, as in AZ 09:460.
-/

public section

open Homogenization
open AnomalousScaling.Root
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

/-- A chain specifying a cutoff lifts to a marked chain for the root count,
with the same terminal count and the child scale marked. -/
theorem exists_twoLevel_marked_chain {d h J0 Nstar h3 : ℕ} [NeZero d] {n L' L m : ℤ}
    (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    (i : pairIndex d n L' L m) (v : Fin d → ℤ)
    (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2))
    {cV : ℤ} {T : Finset ℤ}
    (hroot : IsRoot h Nstar (configWindow hs i v hv) cV T)
    (hcut : IsSpecifiedCutoff n h L (L' - h3) i.1.1 v cV) :
    ∃ (b : ℕ) (W : ℕ → Window d) (T' : Finset ℤ),
      W 0 = childWindow hs.order i ∧ W b = configWindow hs i v hv ∧
      (W (b - 1)).scale = cV ∧ (∀ k < b, (W k).rot = (W (k + 1)).rot) ∧
      IsWindowChain h Nstar T' b (fun k ↦ (W k).scale) (fun k ↦ (W k).centre) ∧
      ∀ ν σ CX δcnt ε₀, rootCountExp ν σ CX δcnt ε₀ h T' (W b) cV =
        rootCountExp ν σ CX δcnt ε₀ h T (W b) cV := by
  classical
  obtain ⟨b, y, l, hb, hchain, hlast⟩ := hcut
  obtain ⟨hy0, hl0, hyb, hlb, hstep⟩ := hchain
  let c := L' - (h3 : ℤ)
  change l b = c at hlb
  let V := configWindow hs i v hv
  have hc : n + 2 ≤ c := hs.2.2.2.2.2.2.2.1
  have hl (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ b) :
      ((k - j : ℕ) : ℤ) * h ≤ l j - l k := by
    induction k with
    | zero =>
      have : j = 0 := by omega
      subst j
      simp
    | succ k ih =>
      by_cases hj : j ≤ k
      · have he : k + 1 - j = k - j + 1 := by omega
        rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have := ih hj (by omega)
        have := (hstep k (by omega)).1
        omega
      · have : j = k + 1 := by omega
        subst j
        simp
  have hdown {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ b) : l k ≤ l j :=
    sub_nonneg.1 ((by positivity : 0 ≤ ((k - j : ℕ) : ℤ) * h).trans (hl j k hjk hk))
  have hlc (k : ℕ) (hk : k ≤ b) : n + 2 ≤ l k :=
    hc.trans (hlb ▸ hdown hk le_rfl)
  have hgrid (k : ℕ) (hk : k ≤ b) (a : Fin d) : (3 : ℤ) ^ (l k - 2 - n).toNat ∣ y k a := by
    induction k with
    | zero => rw [hl0, hy0]; exact i.2.1.1 a
    | succ k ih =>
      have hdiv := pow_dvd_pow (3 : ℤ)
        (Int.toNat_le_toNat (sub_le_sub_right (sub_le_sub_right (hdown (j := k) (by omega) hk) 2) n))
      have hy := (hstep k (by omega)).2.1 a
      simpa [Pi.sub_apply] using dvd_add hy (hdiv.trans (ih (by omega)))
  let W (k : ℕ) : Window d := if hk : k ≤ b then rootWindow n (l k) (y k) (hlc k hk) (hgrid k hk) else V
  have hW (k : ℕ) (hk : k ≤ b) : W k = rootWindow n (l k) (y k) (hlc k hk) (hgrid k hk) :=
    dite_eq_left hk
  have hWr (k : ℕ) (hk : k ≤ b) : (W k).rot = 1 := by rw [hW k hk]; rfl
  have hWs (k : ℕ) (hk : k ≤ b) : (W k).scale = l k := by rw [hW k hk]; rfl
  have hWy (k : ℕ) (hk : k ≤ b) : (W k).centre = latticePt n (y k) := by rw [hW k hk]; rfl
  have hterm : W b = V := by
    rw [hW b le_rfl]
    have h : ∀ (l₀ : ℤ) (y₀ : Fin d → ℤ) (hn : n + 2 ≤ l₀)
        (hd : ∀ k, (3 : ℤ) ^ (l₀ - 2 - n).toNat ∣ y₀ k),
        l₀ = c → y₀ = v → rootWindow n l₀ y₀ hn hd = V := by
      intro l₀ y₀ hn hd hl₀ hy₀
      subst l₀
      subst y₀
      rfl
    exact h _ _ _ _ hlb hyb
  have hstart : W 0 = childWindow hs.order i := by
    rw [hW 0 (Nat.zero_le _)]
    have h : ∀ (l₀ : ℤ) (y₀ : Fin d → ℤ) (hn : n + 2 ≤ l₀)
        (hd : ∀ k, (3 : ℤ) ^ (l₀ - 2 - n).toNat ∣ y₀ k),
        l₀ = L → y₀ = i.1.1 → rootWindow n l₀ y₀ hn hd = childWindow hs.order i := by
      intro l₀ y₀ hn hd hl₀ hy₀
      subst l₀
      subst y₀
      rfl
    exact h _ _ _ _ hl0 hy0
  let S := (Finset.range (b + 1)).image l
  let T' := T.filter (· ≤ c) ∪ S
  have hS (k : ℕ) (hk : k ≤ b) : l k ∈ S :=
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
  have hSc : ∀ s ∈ S, c ≤ s := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hlb ▸ hdown (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) le_rfl
  have hMarked : IsMarkedScales h S := by
    intro s hs t ht hst
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    rcases lt_or_gt_of_ne (show j ≠ k from fun e ↦ hst (congrArg l e)) with hlt | hgt
    · have hbound := hl j k hlt.le hk'
      have hmul := mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ ((k - j : ℕ) : ℤ) by omega) (by positivity : (0 : ℤ) ≤ h)
      rw [one_mul] at hmul
      exact (hmul.trans hbound).trans (le_abs_self _)
    · have hbound := hl k j hgt.le hj'
      have hmul := mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ ((j - k : ℕ) : ℤ) by omega) (by positivity : (0 : ℤ) ≤ h)
      rw [one_mul] at hmul
      rw [abs_sub_comm]
      exact (hmul.trans hbound).trans (le_abs_self _)
  have hcT : c ∈ T := hroot.2.2.1
  refine ⟨b, W, T', hstart, hterm, (hWs _ (Nat.sub_le ..)).trans hlast,
    fun k hk ↦ (hWr _ hk.le).trans (hWr _ (by omega)).symm,
    ⟨hb, isMarkedScales_splice hroot.2.2.2 hMarked hcT (hlb ▸ hS b le_rfl) hSc,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    have hk : (k : ℕ) ≤ b := Nat.le_of_lt_succ k.isLt
    change (W k.val).scale ∈ T'
    rw [hWs _ hk]
    exact Finset.mem_union_right _ (hS k hk)
  · intro k
    change (h : ℤ) ≤ (W k.val).scale - (W (k.val + 1)).scale
    rw [hWs _ k.isLt.le, hWs _ k.isLt]
    exact (hstep k k.isLt).1
  · change (W 0).scale - (W b).scale ≤ (Nstar : ℤ) * h
    rw [hWs _ (Nat.zero_le _), hWs _ le_rfl, hl0, hlb]
    exact (sub_le_sub_right hs.2.1.le _).trans hs.2.2.2.2.2.2.2.2
  · intro k
    exact (W k).centre_mem
  · intro k
    change (W (k.val + 1)).centre ∈ (W k.val).centre +ᵥ openCubeSet (originCube d ((W k.val).scale - 2))
    rw [hWy _ k.isLt, hWy _ k.isLt.le,
      hWs _ k.isLt.le, Set.mem_vadd_set_iff_neg_vadd_mem]
    have hy := (hstep k k.isLt).2.2
    have he : -latticePt n (y k) +ᵥ latticePt n (y (k + 1)) =
        latticePt n (y (k + 1) - y k) := by
      funext a
      simp only [vadd_eq_add, latticePt, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, Int.cast_sub]
      ring
    rw [he]
    exact hy
  · intro ν σ CX δcnt ε₀
    rw [hterm]
    exact rootCountExp_splice ν σ CX δcnt ε₀ h T S V cV hSc hcT

end AnomalousScaling.TwoLevel
