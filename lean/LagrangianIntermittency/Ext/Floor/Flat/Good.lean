module

public import LagrangianIntermittency.Ext.Floor.BadScales.Defs
public import AnomalousScaling.Frozen.Defs.latticePt
import LagrangianIntermittency.Ext.Floor.BadScales.Crossings
import LagrangianIntermittency.Ext.Floor.BadScales.Shell

/-! # The long-shell remainder at a tested site

Section 9.4, `sections/06-floor.tex:170–179`.
The truncated test and the diagonal long-shell sum control the full charge. -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem floorFlat_gauge_bound (u : ShellField d) {x z : Vec d} {i j : ℤ}
    (hsub : cubeSetAt z i ⊆ cubeSetAt x j) :
    localCubeDerivNorm i (ShellField.translate z u) ≤
        localCubeDerivNorm j (ShellField.translate x u) ∧
      localCubeSecondDerivNorm i (ShellField.translate z u) ≤
        localCubeSecondDerivNorm j (ShellField.translate x u) := by
  have hmem {y : Vec d} (hy : y ∈ openCubeSet (originCube d i)) :
      y + z - x ∈ openCubeSet (originCube d j) :=
    mem_cubeSetAt_iff.mp (hsub (mem_cubeSetAt_iff.mpr (by rwa [add_sub_cancel_right])))
  constructor
  · apply localCubeDerivNorm_le_of_forall _ _ (localCubeDerivNorm_nonneg _ _)
    intro y hy
    have h := matrixDerivativeNorm_deriv_le_localCubeDerivNorm j (ShellField.translate x u) (hmem hy)
    simpa only [ShellField.translate_deriv, sub_add_cancel] using h
  · apply localCubeSecondDerivNorm_le_of_forall _ _ (localCubeSecondDerivNorm_nonneg _ _)
    intro y hy
    have h := matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm
      j (ShellField.translate x u) (hmem hy)
    simpa only [ShellField.translate_secondDeriv, sub_add_cancel] using h

private theorem floorFlat_charge_compare (M : ABKModel d) (ω : ℤ → ShellField d)
    {i j : ℤ} (hij : i ≤ j) {z x : Vec d} (hsub : cubeSetAt z i ⊆ cubeSetAt x j) :
    floorCharge M i j hij z ω ≤
      (3 : ℝ) ^ (-(1 - M.gamma) * ((j : ℝ) - i)) * floorCharge M j j le_rfl x ω := by
  obtain ⟨hg, hh⟩ := floorFlat_gauge_bound (ω j) hsub
  have hrewrite (k : ℤ) (hk : k ≤ j) (y : Vec d) :
      floorCharge M k j hk y ω = (3 : ℝ) ^ ((1 - M.gamma) * (k : ℝ)) *
        (localCubeDerivNorm k (ShellField.translate y (ω j)) +
          (3 : ℝ) ^ k * localCubeSecondDerivNorm k (ShellField.translate y (ω j))) := by
    unfold floorCharge
    have hexp : (3 : ℝ) ^ ((1 - M.gamma) * (k : ℝ)) =
        (3 : ℝ) ^ ((2 - M.gamma) * (k : ℝ)) * (3 : ℝ) ^ (-k) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Int.cast_neg]
      congr 1
      ring
    rw [hexp, zpow_neg]
    have hn : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  rw [hrewrite i hij z, hrewrite j le_rfl x, ← mul_assoc, ← Real.rpow_add (by norm_num)]
  have he : -(1 - M.gamma) * ((j : ℝ) - i) + (1 - M.gamma) * (j : ℝ) =
      (1 - M.gamma) * (i : ℝ) := by ring
  rw [he]
  refine mul_le_mul_of_nonneg_left (add_le_add hg ?_) (by positivity)
  exact mul_le_mul (zpow_le_zpow_right₀ (by norm_num) hij) hh
    (localCubeSecondDerivNorm_nonneg _ _) (by positivity)

private theorem floorFlat_long_pointwise (M : ABKModel d) (ω : ℤ → ShellField d)
    (hγ : M.gamma ≤ 1 / 2) {k j : ℤ} (hkj : k < j) (x : Vec d) {r : ℕ} {hr : 4 ≤ r}
    {Γ : List (Fin d → ℤ)} (hΓ : IsFloorCrossing r hr Γ) {v : Fin d → ℤ} (hv : v ∈ Γ.tail) :
    floorCharge M (k - r) j (by omega) (x + latticePt (k - r - 2) v) ω ≤
      (3 : ℝ) ^ (-(1 - M.gamma) * (r : ℝ)) *
        ((3 : ℝ) ^ (-(((j - k : ℤ) : ℝ)) / 2) * floorCharge M j j le_rfl x ω) := by
  have hs : cubeSetAt (x + latticePt (k - r - 2) v) (k - r) ⊆ cubeSetAt x j := by
    intro y hy
    have hh := (hΓ.closedCubeAt_subset hv x k (cubeSetAt_subset_closedCubeAt _ _ hy)).1
    rw [cubeSetAt_eq_ball, show (1 / 2 : ℝ) * (3 : ℝ) ^ j = (3 : ℝ) ^ j / 2 by ring]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) hkj.le) (by norm_num)) hh
  refine (floorFlat_charge_compare M ω (by omega) hs).trans ?_
  rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (floorCharge_nonneg M j j le_rfl x ω)
  push_cast
  have hj : (k : ℝ) ≤ j := by exact_mod_cast hkj.le
  nlinarith only [mul_nonneg (show 0 ≤ 1 / 2 - M.gamma by linarith only [hγ])
    (sub_nonneg.mpr hj)]

private theorem floorFlat_geometric {B : ℝ} :
    Summable fun l : ℕ ↦ B * (3 : ℝ) ^ (-(l : ℝ) / 8) := by
  have h (l : ℕ) : (3 : ℝ) ^ (-(l : ℝ) / 8) = ((3 : ℝ) ^ (-1 / 8 : ℝ)) ^ l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  simp only [h]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left B

/-- At a locally good tested site, the long-shell bound supplies the remaining half
of the full good-cube threshold. -/
theorem floorFlat_good_of_truncated {Cgood a₀ δ₀ b₀ : ℝ} (hCgood : 0 < Cgood)
    (ha₀ : 0 < a₀) (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hb₀ : 0 < b₀)
    (hb : b₀ * ∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8) ≤ a₀ / 2)
    (M : ABKModel d) (hγ : M.gamma ≤ 1 / 2) (x : Vec d) (k : ℤ)
    {r : ℕ} {hr : 4 ≤ r} {Γ : List (Fin d → ℤ)} (hΓ : IsFloorCrossing r hr Γ)
    {v : Fin d → ℤ} (hv : v ∈ Γ.tail) (ω : Cutoff.CutoffSample d)
    (hG : ω ∈ goodCubeEvent M Cgood (k - r) (x + latticePt (k - r - 2) v) δ₀)
    (hlocal : ∀ l : ℕ, l ≤ r →
      floorCharge M (k - r) (k - r + l) (by omega)
        (x + latticePt (k - r - 2) v) ω.1 ≤
        b₀ * δ₀ * (Real.sqrt M.gamma)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8))
    (hlong : (∑' j : {j : ℤ // k < j},
      ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) *
        floorCharge M j.1 j.1 le_rfl x ω.1)) ≤
      ENNReal.ofReal (a₀ * δ₀ * (Real.sqrt M.gamma)⁻¹ *
        (3 : ℝ) ^ ((1 - M.gamma) * (r : ℝ)) / 2)) :
    IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ (k - r) (x + latticePt (k - r - 2) v) ω := by
  classical
  refine ⟨hG, ?_⟩
  let i : ℤ := k - r
  let z := x + latticePt (k - r - 2) v
  let J := {j : ℤ // i ≤ j}
  let B := δ₀ * (Real.sqrt M.gamma)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity [hδ₀.1]
  let g (j : J) : ℝ≥0∞ := ENNReal.ofReal (floorCharge M i j.1 j.2 z ω.1)
  let e : ℕ ↪ J := ⟨fun l ↦ ⟨i + l, by omega⟩, by
    intro l l' h
    have hh := congrArg Subtype.val h
    dsimp at hh
    omega⟩
  let F := (Finset.range (r + 1)).map e
  have hfin : ∑ j ∈ F, g j ≤ ENNReal.ofReal (a₀ * B / 2) := by
    rw [Finset.sum_map]
    refine (Finset.sum_le_sum (s := Finset.range (r + 1)) (f := fun l ↦ g (e l)) (g := fun l ↦ ENNReal.ofReal
      (b₀ * B * (3 : ℝ) ^ (-(l : ℝ) / 8))) fun l hl ↦ ?_).trans ?_
    · apply ENNReal.ofReal_le_ofReal
      change floorCharge M (k - r) (k - r + l) _ (x + latticePt (k - r - 2) v) ω.1 ≤ _
      simpa only [B, mul_assoc] using hlocal l (by have := Finset.mem_range.mp hl; omega)
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hs := floorFlat_geometric (B := b₀ * B)
      have hsum := hs.sum_le_tsum (Finset.range (r + 1)) (fun l _ ↦ by positivity)
      rw [tsum_mul_left] at hsum
      refine hsum.trans ?_
      have h := mul_le_mul_of_nonneg_right hb hB
      linarith only [h, show b₀ * B * (∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8)) =
        (b₀ * (∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8))) * B by ring]
  let T (j : {j : ℤ // k < j}) :=
    ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) *
      floorCharge M j.1 j.1 le_rfl x ω.1)
  let α : ℝ := (3 : ℝ) ^ (-(1 - M.gamma) * (r : ℝ))
  have hgt (j : ↥(F : Set J)ᶜ) : k < j.1.val := by
    by_contra! h
    have hj : j.1 ∈ F := Finset.mem_map.mpr ⟨(j.1.val - i).toNat,
      Finset.mem_range.mpr (by have := j.1.property; dsimp [i] at *; omega),
      Subtype.ext (by have := j.1.property; change i + _ = j.1.val; omega)⟩
    exact j.2 hj
  let e' (j : ↥(F : Set J)ᶜ) : {j : ℤ // k < j} := ⟨j.1.val, hgt j⟩
  have he' : Function.Injective e' := by
    intro j j' h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : {j : ℤ // k < j} ↦ t.val) h))
  have htail : (∑' j : ↥(F : Set J)ᶜ, g j.val) ≤ ENNReal.ofReal (a₀ * B / 2) := by
    calc
      _ ≤ ∑' j, ENNReal.ofReal α * T (e' j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        rw [← ENNReal.ofReal_mul (by dsimp [α]; positivity)]
        exact ENNReal.ofReal_le_ofReal (floorFlat_long_pointwise M ω.1 hγ (hgt j) x hΓ hv)
      _ ≤ ENNReal.ofReal α * (∑' j, T j) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective he' T
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal
          (a₀ * B * (3 : ℝ) ^ ((1 - M.gamma) * (r : ℝ)) / 2) :=
        by
          gcongr
          simpa only [T, B, mul_assoc] using hlong
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by dsimp [α]; positivity)]
        congr 1
        dsimp only [α]
        rw [show -(1 - M.gamma) * (r : ℝ) = -((1 - M.gamma) * (r : ℝ)) by ring,
          Real.rpow_neg (by norm_num)]
        have hn : (3 : ℝ) ^ ((1 - M.gamma) * (r : ℝ)) ≠ 0 := by positivity
        field_simp
  change (∑' j, g j) ≤ ENNReal.ofReal (a₀ * δ₀ * (Real.sqrt M.gamma)⁻¹)
  rw [← ENNReal.sum_add_tsum_compl F g]
  refine (add_le_add hfin htail).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [B]
  ring

end LagrangianIntermittency
