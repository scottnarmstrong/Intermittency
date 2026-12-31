module

public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Frozen.sub_mem_cellIndex

/-!
# Two-level configurations: scales, cubes and chains

AZ Definition 9.1(a) (`d.two.level`, `sections/09-two-levels.tex:33-43`). The scales are
`m > L > L'` and the root scale `c = L' - h₃`. Lattice points are `latticePt n z = 3^n z`. The
child `W_z` and the grandchild `W'` are the pairs `i = (z, z')` of `AnomalousScaling.pairIndex d n L' L m`,
with `W_z = cube (latticePt n i.1.1) L`, `I_z = cube (latticePt n i.1.1) (L - 2)`,
`W' = cube (latticePt n i.1.2) L'` and `I' = cube (latticePt n i.1.2) (L' - 2)`. The root window
is `V = cube (latticePt n v) c`, where `v - i.1.2 ∈ subcubeIndex d n (c - 2) (L' - 2)`: its inner
cube is one of the cubes of scale `c - 2` tiling `I'`. For `h₃ = 0` this forces `V = W'`.
-/

public section

open MeasureTheory Homogenization
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ} {h J0 Nstar h3 : ℕ}

/-- The scales of a two-level configuration (`09:34`), with root scale `c = L' - h₃`. -/
@[expose] def IsTwoScales (n : ℤ) (h J0 Nstar h3 : ℕ) (L' L m : ℤ) : Prop :=
  L' < L ∧ L < m ∧ (h : ℤ) ≤ m - L ∧ m - L ≤ J0 * h ∧ (h : ℤ) ≤ L - L' ∧ L - L' ≤ J0 * h ∧
    (h3 = 0 ∨ h3 = h) ∧ n + 2 ≤ L' - h3 ∧ m - (L' - h3) ≤ Nstar * h

theorem IsTwoScales.order (hs : IsTwoScales n h J0 Nstar h3 L' L m) :
    n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := by
  obtain ⟨h1, h2, -, -, -, -, -, h8, -⟩ := hs
  exact ⟨h8.trans (sub_le_self _ (Int.natCast_nonneg _)), h1.le, h2.le⟩

/-- The root window `V = (Id, 3^n v, c)` in the sense of Definition 7.1. -/
@[expose] noncomputable def rootWindow (n c : ℤ) (v : Fin d → ℤ) (hc : n + 2 ≤ c)
    (hv : ∀ k, (3 : ℤ) ^ (c - 2 - n).toNat ∣ v k) : AnomalousScaling.Root.Window d where
  rot := 1
  centre := latticePt n v
  scale := c
  centre_mem := by
    choose z hz using hv
    refine ⟨z, funext fun k ↦ ?_⟩
    have h : (3 : ℝ) ^ n * (3 : ℝ) ^ (c - 2 - n).toNat = (3 : ℝ) ^ (c - 2) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        Int.toNat_of_nonneg (by lia)]
      congr 1
      ring
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, hz k]
    push_cast
    rw [← mul_assoc, h]

private theorem three_pow_dvd {a b : ℤ} (hab : a ≤ b) {z : ℤ}
    (hz : (3 : ℤ) ^ (b - n).toNat ∣ z) : (3 : ℤ) ^ (a - n).toNat ∣ z :=
  (pow_dvd_pow 3 (Int.toNat_le_toNat (sub_le_sub_right hab n))).trans hz

/-- The centre of the root window lies in `3^{c-2} ℤ^d`, as `rootWindow` requires. -/
theorem dvd_rootCentre {c : ℤ} (hc : c ≤ L') (hL : L' ≤ L) {i : (Fin d → ℤ) × (Fin d → ℤ)}
    (hi : i ∈ pairIndex d n L' L m) {v : Fin d → ℤ}
    (hv : v - i.2 ∈ subcubeIndex d n (c - 2) (L' - 2)) (k : Fin d) :
    (3 : ℤ) ^ (c - 2 - n).toNat ∣ v k := by
  have h1 := hv.1 k
  have h2 := three_pow_dvd (a := c - 2) (b := L' - 2) (by lia) (hi.2.1 k)
  have h3 := three_pow_dvd (a := c - 2) (b := L - 2) (by lia) (hi.1.1 k)
  have h := dvd_add (dvd_add h1 h2) h3
  simpa [Pi.sub_apply] using h

/-- The grandchild centre is relative to the child: `v - z` is a subcube index of `I_z`. -/
theorem sub_mem_subcubeIndex_child {c : ℤ} (hc : c ≤ L') (hL : L' ≤ L)
    {i : (Fin d → ℤ) × (Fin d → ℤ)} (hi : i ∈ pairIndex d n L' L m) {v : Fin d → ℤ}
    (hv : v - i.2 ∈ subcubeIndex d n (c - 2) (L' - 2)) :
    v - i.1 ∈ subcubeIndex d n (c - 2) (L - 2) := by
  refine ⟨fun k ↦ ?_, sub_mem_cellIndex (by lia) hv.2 hi.2⟩
  have h := dvd_add (hv.1 k)
    (three_pow_dvd (a := c - 2) (b := L' - 2) (by lia) (hi.2.1 k))
  simpa [Pi.sub_apply] using h

/-! ### Chains and specified cutoffs (`09:41-43`) -/

/-- A chain of `b` steps from the cube `3^n z + □_L` to the cube `3^n v + □_c`: cubes
`3^n y_k + □_{l_k}`, `0 ≤ k ≤ b`, with `y_k ∈ 3^{l_k-2} ℤ^d` in the inner cube of the previous
cube and `l_{k-1} - l_k ≥ h`. -/
@[expose] def IsTwoChain (n : ℤ) (h : ℕ) (L c : ℤ) (z v : Fin d → ℤ) (b : ℕ)
    (y : ℕ → Fin d → ℤ) (l : ℕ → ℤ) : Prop :=
  y 0 = z ∧ l 0 = L ∧ y b = v ∧ l b = c ∧
    ∀ k < b, (h : ℤ) ≤ l k - l (k + 1) ∧
      y (k + 1) - y k ∈ subcubeIndex d n (l (k + 1) - 2) (l k - 2)

/-- The specified cutoffs of `V`: the scales of the last but one cube of the chains from `W_z`
to `V`. -/
@[expose] def IsSpecifiedCutoff (n : ℤ) (h : ℕ) (L c : ℤ) (z v : Fin d → ℤ) (cV : ℤ) : Prop :=
  ∃ b y l, 0 < b ∧ IsTwoChain n h L c z v b y l ∧ l (b - 1) = cV

/-- `L` is a specified cutoff of `V`, for the chain `W_z, V`. -/
theorem isSpecifiedCutoff_child (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    {i : (Fin d → ℤ) × (Fin d → ℤ)} (hi : i ∈ pairIndex d n L' L m) {v : Fin d → ℤ}
    (hv : v - i.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)) :
    IsSpecifiedCutoff n h L (L' - h3) i.1 v L := by
  have hgap : (h : ℤ) ≤ L - (L' - h3) := by
    have := hs.2.2.2.2.1
    lia
  refine ⟨1, fun k ↦ if k = 0 then i.1 else v, fun k ↦ if k = 0 then L else L' - h3, one_pos,
    ⟨rfl, rfl, rfl, rfl, fun k hk ↦ ?_⟩, rfl⟩
  obtain rfl : k = 0 := by lia
  exact ⟨hgap, sub_mem_subcubeIndex_child (sub_le_self _ (Int.natCast_nonneg _)) hs.order.2.1
    hi hv⟩

/-- If `h₃ = h`, then `L'` is a specified cutoff of `V`, for the chain `W_z, W', V`. -/
theorem isSpecifiedCutoff_grandchild (hs : IsTwoScales n h J0 Nstar h L' L m)
    {i : (Fin d → ℤ) × (Fin d → ℤ)} (hi : i ∈ pairIndex d n L' L m) {v : Fin d → ℤ}
    (hv : v - i.2 ∈ subcubeIndex d n (L' - h - 2) (L' - 2)) :
    IsSpecifiedCutoff n h L (L' - h) i.1 v L' := by
  refine ⟨2, fun k ↦ if k = 0 then i.1 else if k = 1 then i.2 else v,
    fun k ↦ if k = 0 then L else if k = 1 then L' else L' - h, two_pos,
    ⟨rfl, rfl, rfl, rfl, fun k hk ↦ ?_⟩, rfl⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by lia
  · exact ⟨hs.2.2.2.2.1, hi.2⟩
  · exact ⟨by simp, hv⟩

end AnomalousScaling.TwoLevel
