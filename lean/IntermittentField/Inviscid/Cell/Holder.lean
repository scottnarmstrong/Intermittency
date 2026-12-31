module

public import SpontaneousStochasticity.Perturb.HolderCalculus
public import SpontaneousStochasticity.Pairing.Basic

/-!
# The Hölder seminorm of a recentered load

`sections/07-inviscid.tex:90`. If `w` is `α`-Hölder with constant `P` on a cube, then `w - c` is
bounded by `P (d r)^α`, and a vector field `D` that is bounded by `A` and Lipschitz with constant
`B` gives the product `(w - c) D` an `α`-Hölder seminorm at most `P (A + d r B)`.
-/

public section

open Homogenization MeasureTheory Set SpontaneousStochasticity Pairing Perturb
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The pointwise product estimate. -/
theorem ivcell_product_pair {x y : Vec d} {α P A B R c : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 < R) (htR : euclideanDist x y ≤ R)
    {w : Vec d → ℝ} {D : Vec d → HilbertVec d}
    (hw : |w x - w y| ≤ P * euclideanDist x y ^ α) (hyw : |w y - c| ≤ P * R ^ α)
    (hDx : ‖D x‖ ≤ A) (hDxy : ‖D x - D y‖ ≤ B * euclideanDist x y) :
    ‖(w x - c) • D x - (w y - c) • D y‖ ≤ P * (A + R * B) * euclideanDist x y ^ α := by
  set t := euclideanDist x y with ht
  have ht0 : 0 ≤ t := euclideanDist_nonneg _ _
  have h1 : (w x - c) • D x - (w y - c) • D y =
      (w x - w y) • D x + (w y - c) • (D x - D y) := by
    simp only [sub_smul, smul_sub]; abel
  have h2 : t = t ^ α * t ^ (1 - α) := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h, Real.zero_rpow hα.1.ne', zero_mul]
    · rw [← Real.rpow_add h]; simp
  have h3 : t ^ (1 - α) ≤ R ^ (1 - α) := Real.rpow_le_rpow ht0 htR (sub_nonneg.2 hα.2)
  have h4 : R ^ α * R ^ (1 - α) = R := by
    rw [← Real.rpow_add hR]; simp
  have hRa : 0 ≤ R ^ α := Real.rpow_nonneg hR.le _
  have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht0 _
  calc ‖(w x - c) • D x - (w y - c) • D y‖
      ≤ |w x - w y| * ‖D x‖ + |w y - c| * ‖D x - D y‖ := by
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Real.norm_eq_abs]; exact le_rfl
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * (t ^ α * R ^ (1 - α))) := by
        gcongr
        calc ‖D x - D y‖ ≤ B * t := hDxy
          _ = B * (t ^ α * t ^ (1 - α)) := by rw [← h2]
          _ ≤ _ := by gcongr
    _ = P * (A + R * B) * t ^ α := by
        have : (P * R ^ α) * (B * (t ^ α * R ^ (1 - α))) = P * (R ^ α * R ^ (1 - α)) * B * t ^ α := by
          ring
        rw [this, h4]; ring


/-- The normalized Hölder size of `(w, g + (w - w z) D)` on a cube `z + □_{n+1}`, where `w` is
`P`-Hölder and `g` is `K`-Hölder of exponent `α = 1 - β`, `D` is bounded by `A` and `B`-Lipschitz. -/
theorem ivcell_pairNorm_le {z : Vec d} {n : ℤ} {β s P A B K : ℝ} (hd : 0 < d) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hs : 0 < s) (hP : 0 ≤ P) (hB : 0 ≤ B) {w : Vec d → ℝ} {g Dv : Vec d → Vec d}
    (hw : ∀ x ∈ openCube z ((3 : ℝ) ^ (n + 1)), ∀ y ∈ openCube z ((3 : ℝ) ^ (n + 1)),
      |w x - w y| ≤ P * euclideanDist x y ^ (1 - β))
    (hg : ∀ x ∈ openCube z ((3 : ℝ) ^ (n + 1)), ∀ y ∈ openCube z ((3 : ℝ) ^ (n + 1)),
      ‖HilbertVec.ofVec (g x) - HilbertVec.ofVec (g y)‖ ≤ K * euclideanDist x y ^ (1 - β))
    (hDx : ∀ x ∈ openCube z ((3 : ℝ) ^ (n + 1)), ‖HilbertVec.ofVec (Dv x)‖ ≤ A)
    (hDxy : ∀ x ∈ openCube z ((3 : ℝ) ^ (n + 1)), ∀ y ∈ openCube z ((3 : ℝ) ^ (n + 1)),
      ‖HilbertVec.ofVec (Dv x) - HilbertVec.ofVec (Dv y)‖ ≤ B * euclideanDist x y) :
    holderPairNorm n β s (openCube z ((3 : ℝ) ^ (n + 1))) w
        (fun x ↦ g x + (w x - w z) • Dv x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-β * (n : ℝ)) * P) +
        ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) *
          (K + P * (A + (d : ℝ) * (3 : ℝ) ^ (n + 1) * B))) := by
  have hr : 0 < (3 : ℝ) ^ (n + 1) := zpow_pos (by norm_num) _
  have hα : 1 - β ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcz : z ∈ openCube z ((3 : ℝ) ^ (n + 1)) := by
    rw [Classical.openCube_eq_supBall z hr]; simpa using hr
  have hR : 0 < (d : ℝ) * (3 : ℝ) ^ (n + 1) := mul_pos (by exact_mod_cast hd) hr
  have h1 : pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ (n + 1))) (1 - β) w ≤
      ENNReal.ofReal P := perturb_holder_le_of_pairs fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using hw x hx y hy
  have h2 : pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ (n + 1))) (1 - β)
      (HilbertVec.ofVec ∘ fun x ↦ g x + (w x - w z) • Dv x) ≤
      ENNReal.ofReal (K + P * (A + (d : ℝ) * (3 : ℝ) ^ (n + 1) * B)) := by
    refine perturb_holder_le_of_pairs fun x hx y hy ↦ ?_
    have h3 := ivcell_product_pair (w := w) (c := w z) (D := fun x ↦ HilbertVec.ofVec (Dv x)) hα hP hB hR (perturb_cube_diameter hr hx hy) (hw x hx y hy)
      ((hw y hy z hcz).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _)
        (perturb_cube_diameter hr hy hcz) hα.1.le) hP)) (hDx x hx) (hDxy x hx y hy)
    have he (x : Vec d) : HilbertVec.ofVec (g x + (w x - w z) • Dv x) =
        HilbertVec.ofVec (g x) + (w x - w z) • HilbertVec.ofVec (Dv x) := by
      simp only [← HilbertVec.ofVecL_apply, map_add, map_smul]
    simp only [Function.comp_apply, he]
    calc _ = ‖(HilbertVec.ofVec (g x) - HilbertVec.ofVec (g y)) +
          ((w x - w z) • HilbertVec.ofVec (Dv x) - (w y - w z) • HilbertVec.ofVec (Dv y))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hg x hx y hy, h3])
  unfold holderPairNorm
  calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-β * (n : ℝ))) * ENNReal.ofReal P +
        ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) *
          ENNReal.ofReal (K + P * (A + (d : ℝ) * (3 : ℝ) ^ (n + 1) * B)) :=
        add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)
    _ = _ := by
        have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-β * (n : ℝ)) := Real.rpow_nonneg (by norm_num) _
        have h4 : (0 : ℝ) ≤ s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) :=
          mul_nonneg (inv_nonneg.2 hs.le) (Real.rpow_nonneg (by norm_num) _)
        rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul h4]

end IntermittentField
