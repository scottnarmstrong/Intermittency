module

public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Slopes.SecondRemainder.Geometry
import AZCondensed.Slopes.Conditional.Ladder

/-! # The initial triple, terminal pair, and successor pairs. -/

public section

namespace AZCondensed.Slopes

/-- The block length is positive in the local parameter range. -/
theorem tilt_blockLength_pos {γ : ℝ} (hγ : 0 < γ) (hγ₄ : γ ≤ 1 / 4) :
    0 < blockLength γ :=
  Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))

/-- The first triple has the scales `m`, `m-h`, and `L'`. -/
theorem tilt_first_triple {n g₀ h : ℤ} {J k : ℕ} (hh : 0 < h)
    (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + h + 1) (hJ : 64 ≤ J) (hk : 3 * J ≤ k) :
    let s := threeScaleLadder n g₀ h J k
    let m := ladderScale g₀ h k
    s[0]? = some m ∧ s[1]? = some (m - h) ∧ s[2]? = some (m - ((J : ℤ) + 1) * h) := by
  intro s m
  have he : s = List.ofFn (slopeScale n g₀ h J k) :=
    threeScaleLadder_eq_slopeScales hh hg₀ hg₁ hJ hk
  let q := (k - 1) / J
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < J)).2 (by omega)
  have h0 : 0 < q + 2 := by omega
  have h1 : 1 < q + 2 := by omega
  have h2 : 2 < q + 2 := by omega
  have hn1 : 1 ≠ q + 1 := by omega
  have hn2 : 2 ≠ q + 1 := by omega
  rw [he]
  simp only [List.getElem?_ofFn, ← show q = (k - 1) / J from rfl, h0, h1, h2,
    dite_true, Option.some.injEq, slopeScale, Fin.val_cast, ite_true, ite_false,
    Nat.one_ne_zero, Nat.reduceEqDiff, hn1, hn2, m, ladderScale, Nat.cast_ofNat, Nat.cast_one,
    sub_self, zero_mul, sub_zero, show (2 : ℤ) - 1 = 1 by norm_num, one_mul]
  exact ⟨trivial, trivial, by ring⟩

private theorem tilt_head_scale (n g₀ h : ℤ) (J k : ℕ) :
    (threeScaleLadder n g₀ h J k)[0]? = some (ladderScale g₀ h k) := rfl

/-- Every pair with upper scale below the initial scale has a predecessor. The
gap of that pair is bounded by the gap of the enclosing triple. -/
theorem tilt_lower_pair_range {γ : ℝ} (hγ : 0 < γ) (hγ₄ : γ ≤ 1 / 4)
    {n g₀ : ℤ} (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1)
    {J k : ℕ} (hJ : 64 ≤ J) (hk : 3 * J ≤ k)
    (i : ℕ) {U L : ℤ} (hUm : U < ladderScale g₀ (blockLength γ) k)
    (hU : (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some U)
    (hL : (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L) :
    n + 2 ≤ L ∧ L ≤ U ∧ U - L ≤ 3 * (J : ℤ) * blockLength γ := by
  let s := threeScaleLadder n g₀ (blockLength γ) J k
  have hh := tilt_blockLength_pos hγ hγ₄
  have hi : 0 < i := by
    by_contra! h
    have he : i = 0 := by omega
    rw [he, tilt_head_scale, Option.some.injEq] at hU
    exact hUm.ne hU.symm
  have hidx : i - 1 + 1 = i := by omega
  have hidx' : i - 1 + 2 = i + 1 := by omega
  have hin : i - 1 < s.length := by
    have : i < s.length := List.getElem?_eq_some_iff.1 hU |>.1
    omega
  have hW : s[i - 1]? = some s[i - 1] := List.getElem?_eq_getElem hin
  obtain ⟨hn, h₁, h₂, h₃⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁
    J k hJ hk (i - 1) hW (hidx ▸ hU) (hidx' ▸ hL)
  have hJh : 0 ≤ (J : ℤ) * blockLength γ := by positivity
  exact ⟨hn, by omega, by omega⟩

/-- A pair whose lower scale is different from the endpoint belongs to a triple. -/
theorem tilt_pair_has_successor (n g₀ h : ℤ) (J k i : ℕ) {L : ℤ}
    (hL : (threeScaleLadder n g₀ h J k)[i + 1]? = some L) (hne : L ≠ n + 2) :
    ∃ c : ℤ, (threeScaleLadder n g₀ h J k)[i + 2]? = some c := by
  let s := threeScaleLadder n g₀ h J k
  have hi : i + 1 < s.length := List.getElem?_eq_some_iff.1 hL |>.1
  by_cases hh : i + 2 < s.length
  · exact ⟨s[i + 2], List.getElem?_eq_getElem hh⟩
  have he : i + 1 = s.length - 1 := by omega
  have hlast : s.getLast? = some (n + 2) := by
    dsimp only [s, threeScaleLadder]
    rw [List.getLast?_append]
    rfl
  rw [List.getLast?_eq_getElem?, ← he, hL] at hlast
  exact False.elim (hne (Option.some.inj hlast))

end AZCondensed.Slopes
