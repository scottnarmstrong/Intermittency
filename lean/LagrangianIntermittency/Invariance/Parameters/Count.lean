module

public import LagrangianIntermittency.Invariance.Parameters.Bounds
public import AnomalousScaling.Frozen.Defs.cube
import Mathlib.Data.Int.Interval

/-! # The parameters of §13: the counts `#𝒵_l ≤ C γ^{-d/12}`

`sections/10-clt.tex:66`: the sets `𝒵₁ = 3^{n₁-1}ℤ^d ∩ (U₁ + □_{n₁})` and `𝒵₂ = 3^{n₂-1}ℤ^d ∩ (U₀ + □_{n₂})`
have at most `C γ^{-d/12}` points. Here `U + □_j` is the Minkowski sum `cube y M + cube (0 : Vec d) j` of the
two open cubes. -/

public section

namespace LagrangianIntermittency.Invariance

open AnomalousScaling Homogenization Real
open scoped Pointwise

variable {d : ℕ}

/-- The number of points `a ∈ ℤ^d` with `a·s` in the box of centre `c` and half-side `R` is at most
`(2R/s + 1)^d`. -/
theorem ltpar_lattice_box_count {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (c : Fin d → ℝ)
    (S : Set (Fin d → ℤ)) (hS : ∀ a ∈ S, ∀ i, c i - R < a i * s ∧ a i * s < c i + R) :
    (S.ncard : ℝ) ≤ (2 * R / s + 1) ^ d := by
  let I : Fin d → Finset ℤ := fun i ↦ Finset.Ioo ⌊(c i - R) / s⌋ ⌈(c i + R) / s⌉
  have hsub : S ⊆ ↑(Fintype.piFinset I) := fun a ha ↦ by
    simp only [Finset.mem_coe, Fintype.mem_piFinset, I, Finset.mem_Ioo]
    intro i
    obtain ⟨h1, h2⟩ := hS a ha i
    refine ⟨?_, ?_⟩
    · have : (c i - R) / s < a i := by rw [div_lt_iff₀ hs]; exact h1
      exact Int.floor_lt.2 this
    · have : (a i : ℝ) < (c i + R) / s := by rw [lt_div_iff₀ hs]; exact h2
      exact Int.lt_ceil.2 this
  have hcard : ∀ i, ((I i).card : ℝ) ≤ 2 * R / s + 1 := fun i ↦ by
    simp only [I, Int.card_Ioo]
    have h1 := Int.lt_floor_add_one ((c i - R) / s)
    have h2 := Int.ceil_lt_add_one ((c i + R) / s)
    have h3 : (2 * R / s : ℝ) = (c i + R) / s - (c i - R) / s := by ring
    have h4 : (0 : ℝ) ≤ 2 * R / s := by positivity
    set u := ⌈(c i + R) / s⌉
    set v := ⌊(c i - R) / s⌋
    have h5 : ((u - v - 1 : ℤ) : ℝ) ≤ 2 * R / s + 1 := by push_cast; linarith
    have h6 : (((u - v - 1).toNat : ℕ) : ℝ) ≤ max ((u - v - 1 : ℤ) : ℝ) 0 := by
      rcases le_or_gt 0 (u - v - 1) with h | h
      · rw [show ((u - v - 1).toNat : ℝ) = ((u - v - 1 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h]
        exact le_max_left _ _
      · simp [Int.toNat_of_nonpos h.le]
    exact h6.trans (max_le h5 (by linarith))
  calc (S.ncard : ℝ) ≤ ((Fintype.piFinset I).card : ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          (Set.ncard_coe_finset _)
    _ = ∏ i, ((I i).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ _i : Fin d, (2 * R / s + 1) := Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hcard i
    _ = (2 * R / s + 1) ^ d := by simp

private theorem ltpar_mem_cube {y u : Vec d} {M : ℤ} (hu : u ∈ cube y M) (i : Fin d) :
    y i - (3 : ℝ) ^ M / 2 < u i ∧ u i < y i + (3 : ℝ) ^ M / 2 := by
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.1 hu
  have := mem_openCubeSet_originCube_iff.1 hw i
  simp only [vadd_eq_add, Pi.add_apply]
  constructor <;> linarith [this.1, this.2]

/-- The set `3^h ℤ^d ∩ (cube y M + cube (0 : Vec d) j)` has at most `(3^{M-h} + 3^{j-h} + 1)^d` points. -/
theorem ltpar_lattice_cube_count (h M j : ℤ) (y : Vec d) :
    ({z : Vec d | (∃ a : Fin d → ℤ, z = fun i ↦ (a i : ℝ) * 3 ^ h) ∧ z ∈ cube y M + cube (0 : Vec d) j}.ncard : ℝ) ≤
      ((3 : ℝ) ^ (M - h) + 3 ^ (j - h) + 1) ^ d := by
  set S : Set (Fin d → ℤ) := {a | (fun i ↦ (a i : ℝ) * 3 ^ h) ∈ cube y M + cube (0 : Vec d) j} with hSdef
  have h3 : (0 : ℝ) < 3 ^ h := zpow_pos (by norm_num) h
  have hZ : {z : Vec d | (∃ a : Fin d → ℤ, z = fun i ↦ (a i : ℝ) * 3 ^ h) ∧
      z ∈ cube y M + cube (0 : Vec d) j} = (fun (a : Fin d → ℤ) (i : Fin d) ↦ (a i : ℝ) * 3 ^ h) '' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, hSdef]
    constructor
    · rintro ⟨⟨a, rfl⟩, hz⟩; exact ⟨a, hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, ha⟩
  have hinj : Function.Injective (fun (a : Fin d → ℤ) (i : Fin d) ↦ (a i : ℝ) * 3 ^ h) := by
    intro a b hab
    funext i
    have := congrFun hab i
    simpa [h3.ne'] using this
  rw [hZ, Set.ncard_image_of_injective _ hinj]
  have hR : (0 : ℝ) ≤ ((3 : ℝ) ^ M + 3 ^ j) / 2 := by positivity
  have := ltpar_lattice_box_count h3 hR y S (fun a ha i ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.1 ha
    have h1 := ltpar_mem_cube hu i
    have h2 := ltpar_mem_cube (y := 0) hv i
    have h4 := congrFun huv i
    simp only [Pi.add_apply, Pi.zero_apply] at h4 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  refine this.trans_eq ?_
  rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
  congr 1
  field_simp

/-- `#𝒵 ≤ 31^d γ^{-d/12}` for `𝒵 = 3^{n-e-1}ℤ^d ∩ (cube y (n+K+i) + cube 0 (n-e))`, `i ≤ 1`, `K = K(γ, r)`,
`3^e ≤ γ^{-b}`, `b ≤ 1/240` (`e = n - n₁` with `i = 1`, or `e = n - n₂` with `i = 0`; see
`ltpar_three_pow_dn1_le`, `ltpar_three_pow_dn2_le`). -/
theorem ltpar_count_le {γ b : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hb : b ≤ 1 / 240) (r : ℤ) (y : Vec d)
    (n : ℤ) {i e : ℕ} (hi : i ≤ 1) (he : (3 : ℝ) ^ e ≤ γ ^ (-b)) :
    ({z : Vec d | (∃ a : Fin d → ℤ, z = fun i ↦ (a i : ℝ) * 3 ^ (n - e - 1)) ∧
      z ∈ cube y (n + ltpar_K γ r + i) + cube (0 : Vec d) (n - e)}.ncard : ℝ) ≤
      31 ^ d * γ ^ (-(d / 12 : ℝ)) := by
  refine (ltpar_lattice_cube_count _ _ _ y).trans ?_
  have e1 : (n + ltpar_K γ r + i) - (n - e - 1) = ltpar_K γ r + ((i + e + 1 : ℕ) : ℤ) := by
    push_cast; ring
  have e2 : (n - (e : ℤ)) - (n - e - 1) = 1 := by ring
  rw [e1, e2, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  have h3 := ltpar_three_zpow_K_le hγ hγ1 r
  have h4 : γ ^ (-b) ≤ γ ^ (-(1 / 240 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hγ hγ1.le (by linarith)
  set X : ℝ := γ ^ (-(11 / 240 : ℝ)) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, Real.rpow_neg hγ.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ _)).2 (Real.rpow_le_one hγ.le hγ1.le (by norm_num))
  have h5 : (3 : ℝ) ^ ltpar_K γ r * 3 ^ (i + e + 1) ≤ 27 * X := by
    have h6 : (3 : ℝ) ^ i ≤ 3 := by
      calc (3 : ℝ) ^ i ≤ 3 ^ 1 := pow_le_pow_right₀ (by norm_num) hi
        _ = 3 := by norm_num
    have h7 : (3 : ℝ) ^ (i + e + 1) ≤ 9 * γ ^ (-(1 / 240 : ℝ)) := by
      rw [pow_add, pow_add, pow_one]
      have h8 : (3 : ℝ) ^ e ≤ γ ^ (-(1 / 240 : ℝ)) := he.trans h4
      calc (3 : ℝ) ^ i * 3 ^ e * 3 ≤ 3 * γ ^ (-(1 / 240 : ℝ)) * 3 := by gcongr
        _ = 9 * γ ^ (-(1 / 240 : ℝ)) := by ring
    have h9 : γ ^ (-(1 / 24 : ℝ)) * γ ^ (-(1 / 240 : ℝ)) = X := by
      rw [hX, ← Real.rpow_add hγ]; norm_num
    calc (3 : ℝ) ^ ltpar_K γ r * 3 ^ (i + e + 1) ≤ 3 * γ ^ (-(1 / 24 : ℝ)) * (9 * γ ^ (-(1 / 240 : ℝ))) :=
          mul_le_mul h3 h7 (by positivity) (by positivity)
      _ = 27 * X := by rw [← h9]; ring
  have h10 : (3 : ℝ) ^ ltpar_K γ r * 3 ^ (i + e + 1) + 3 + 1 ≤ 31 * X := by linarith
  calc ((3 : ℝ) ^ ltpar_K γ r * 3 ^ (i + e + 1) + 3 + 1) ^ d ≤ (31 * X) ^ d :=
        pow_le_pow_left₀ (by positivity) h10 d
    _ = 31 ^ d * X ^ d := mul_pow _ _ _
    _ ≤ 31 ^ d * γ ^ (-(d / 12 : ℝ)) := by
        gcongr
        rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
        exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1.le (by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith)

end LagrangianIntermittency.Invariance
