module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # Collecting the parts of one block

Step 5d(v) of Section 11 (`sections/12-order.tex:211–215`): the triangle inequalities
that pass from the parts of the splitting to the homogeneous part on the large cube,
and from the parts back to the solution on the inner cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ} {x : Vec d}

/-- The homogeneous part minus the best affine function of the large cube. -/
theorem exists_affine_oscillation {l : ℤ} {u w f ψ φ ρ : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (cube x (l + 2))))
    (hf : MemLp f 2 (volume.restrict (cube x l))) (hψ : MemLp ψ 2 (volume.restrict (cube x l)))
    (hφ : MemLp φ 2 (volume.restrict (cube x l))) (hρ : MemLp ρ 2 (volume.restrict (cube x l)))
    (hdec : ∀ y, u y = w y + f y + ψ y + φ y + ρ y) :
    ∃ κ : ℝ, cubeOscillation (cube x l) l
        (fun y ↦ w y + (-1 : ℝ) * affineEval κ (cubeSlope x (l + 2) u) y) ≤
      ((3 : ℝ) ^ (d + 1)) ^ 2 * cubeExcess x (l + 2) u + cubeOscillation (cube x l) l f +
        cubeOscillation (cube x l) l ψ + cubeOscillation (cube x l) l φ +
          cubeOscillation (cube x l) l ρ := by
  obtain ⟨κ, -⟩ := cubeSlope_minimizer hu
  refine ⟨κ, ?_⟩
  set ξ := cubeSlope x (l + 2) u with hξ
  have hℓ := memLp_affine x (l + 2) κ ξ
  let q := fun y ↦ u y + (-1 : ℝ) * affineEval κ ξ y
  have hq : MemLp q 2 (volume.restrict (cube x (l + 2))) := hu.add (hℓ.const_mul (-1))
  have ou : cubeOscillation (cube x l) l q ≤ ((3 : ℝ) ^ (d + 1)) ^ 2 * cubeExcess x (l + 2) u := by
    refine (oscillation_child_le (n := 2) rfl hq).trans
      (mul_le_mul_of_nonneg_left ((oscillation_le_cubeFit hq).trans ?_) (by positivity))
    have h₁ : cubeExcess x (l + 2) q ≤ _ := cubeExcess_add_le hu (hℓ.const_mul (-1))
    have h₂ := cubeExcess_smul_le (-1) hℓ
    rw [cubeExcess_affine, mul_zero] at h₂
    have h₃ : cubeSlope x (l + 2) q = 0 := by
      rw [cubeSlope_add hu (hℓ.const_mul (-1)), cubeSlope_smul (-1) hℓ, cubeSlope_affine, ← hξ]
      module
    rw [cubeFit, h₃, one_mul]
    have h₄ : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    linarith only [h₁, h₂, h₄]
  let q₁ := fun y ↦ q y - f y
  let q₂ := fun y ↦ q₁ y - ψ y
  let q₃ := fun y ↦ q₂ y - φ y
  have hq₀ : MemLp q 2 (volume.restrict (cube x l)) := memLp_child (by omega) hq
  have hq₁ : MemLp q₁ 2 (volume.restrict (cube x l)) := hq₀.sub hf
  have hq₂ : MemLp q₂ 2 (volume.restrict (cube x l)) := hq₁.sub hψ
  have hq₃ : MemLp q₃ 2 (volume.restrict (cube x l)) := hq₂.sub hφ
  have h₁ : cubeOscillation (cube x l) l q₁ ≤ _ := FirstOrder.osa_cubeOscillation_sub_le x l hq₀ hf
  have h₂ : cubeOscillation (cube x l) l q₂ ≤ _ := FirstOrder.osa_cubeOscillation_sub_le x l hq₁ hψ
  have h₃ : cubeOscillation (cube x l) l q₃ ≤ _ := FirstOrder.osa_cubeOscillation_sub_le x l hq₂ hφ
  have h₄ := FirstOrder.osa_cubeOscillation_sub_le x l hq₃ hρ
  have h₅ : (fun y ↦ w y + (-1 : ℝ) * affineEval κ ξ y) = fun y ↦ q₃ y - ρ y := by
    funext y
    dsimp only [q₃, q₂, q₁, q]
    rw [hdec y]
    ring
  rw [h₅]
  linarith only [h₁, h₂, h₃, h₄, ou]

/-- The slope and the excess of the solution on the inner cube from those of its parts. -/
theorem slope_excess_collect {v : ℤ} {u w fa fb ψ φ ρ : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (cube x v))) (hfa : MemLp fa 2 (volume.restrict (cube x v)))
    (hfb : MemLp fb 2 (volume.restrict (cube x v))) (hψ : MemLp ψ 2 (volume.restrict (cube x v)))
    (hφ : MemLp φ 2 (volume.restrict (cube x v))) (hρ : MemLp ρ 2 (volume.restrict (cube x v)))
    (hdec : ∀ y, u y = w y + (fa y + fb y) + ψ y + φ y + ρ y) (T : Mat d) (ξ : Vec d) :
    vecNorm (cubeSlope x v u - matVecMul (1 + T) ξ) + cubeExcess x v u ≤
      (vecNorm (cubeSlope x v w - ξ) + cubeExcess x v w) +
        (vecNorm (cubeSlope x v fa - matVecMul T ξ) + cubeExcess x v fa) +
          (cubeFit 1 x v fb + cubeFit 1 x v ψ + cubeFit 1 x v φ + cubeFit 1 x v ρ) := by
  let r₂ := fun y ↦ φ y + ρ y
  let r₁ := fun y ↦ ψ y + r₂ y
  let r := fun y ↦ fb y + r₁ y
  have hr₂ : MemLp r₂ 2 (volume.restrict (cube x v)) := hφ.add hρ
  have hr₁ : MemLp r₁ 2 (volume.restrict (cube x v)) := hψ.add hr₂
  have hr : MemLp r 2 (volume.restrict (cube x v)) := hfb.add hr₁
  have h₁ : cubeFit 1 x v r ≤ _ := cubeFit_add_le hfb hr₁
  have h₂ : cubeFit 1 x v r₁ ≤ _ := cubeFit_add_le hψ hr₂
  have h₃ : cubeFit 1 x v r₂ ≤ _ := cubeFit_add_le hφ hρ
  let p := fun y ↦ w y + fa y
  have hp : MemLp p 2 (volume.restrict (cube x v)) := hw.add hfa
  have hu : u = fun y ↦ p y + r y := by
    funext y
    rw [hdec y]
    dsimp only [p, r, r₁, r₂]
    ring
  have hslope : cubeSlope x v u = cubeSlope x v w + cubeSlope x v fa + cubeSlope x v r := by
    rw [hu, cubeSlope_add hp hr, cubeSlope_add hw hfa]
  have hexc : cubeExcess x v u ≤ cubeExcess x v p + cubeExcess x v r := by
    rw [hu]
    exact cubeExcess_add_le hp hr
  have hexc' : cubeExcess x v p ≤ _ := cubeExcess_add_le hw hfa
  have hone : matVecMul (1 + T) ξ = ξ + matVecMul T ξ := by
    rw [add_matVecMul]
    exact congrArg (· + _) (Matrix.one_mulVec ξ)
  have h₄ : cubeSlope x v u - matVecMul (1 + T) ξ = (cubeSlope x v w - ξ) +
      (cubeSlope x v fa - matVecMul T ξ) + cubeSlope x v r := by
    rw [hslope, hone]
    abel
  have h₅ := chain_vecNorm_add_le ((cubeSlope x v w - ξ) + (cubeSlope x v fa - matVecMul T ξ))
    (cubeSlope x v r)
  have h₆ := chain_vecNorm_add_le (cubeSlope x v w - ξ) (cubeSlope x v fa - matVecMul T ξ)
  rw [h₄]
  have h₇ : cubeFit 1 x v r = vecNorm (cubeSlope x v r) + cubeExcess x v r := by
    rw [cubeFit, one_mul]
  linarith only [h₁, h₂, h₃, h₅, h₆, h₇, hexc, hexc']

/-- The size of the homogeneous part, in numbers. -/
theorem collect_distance {D C E Φ m b h : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hEΦ : E ≤ Φ) (hΦ : 0 ≤ Φ) (hm : m ≤ 1) (hb : b ≤ 1) (hh : h ≤ 1) :
    D * E + E + (m + C * b + h) * Φ ≤ (D + 3 + C) * Φ := by
  have h₁ := mul_le_mul_of_nonneg_left hEΦ hD
  have h₂ := mul_le_mul_of_nonneg_right hm hΦ
  have h₃ := mul_le_mul_of_nonneg_right hh hΦ
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) hΦ
  linarith only [h₁, h₂, h₃, h₄, hEΦ]

/-- The final bookkeeping of the inner cube, in numbers. -/
theorem collect_total {D C C' E Φ A τ m b h S : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hE : 0 ≤ E) (hΦ : 0 ≤ Φ) (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hS : 0 ≤ S) :
    C' * ((D * E + E + (m + C * b + h) * Φ) + 16 * (D + 3 + C) * Φ * S) + A * Φ +
        (τ * Φ + 15 * (C * (b * Φ)) + E + h * Φ) ≤
      (C' * (100 * (D + 3 + C)) + 16 * C + 2) * (E + (A + τ + m + b + h + S) * Φ) := by
  have nA := mul_nonneg hA hΦ
  have nτ := mul_nonneg hτ hΦ
  have nm := mul_nonneg hm hΦ
  have nb := mul_nonneg hb hΦ
  have nh := mul_nonneg hh hΦ
  have nS := mul_nonneg hS hΦ
  set X := E + (A + τ + m + b + h + S) * Φ with hX
  have hX₀ : 0 ≤ X := by linarith only [hX, hE, nA, nτ, nm, nb, nh, nS]
  have hY : D * E + E + (m + C * b + h) * Φ ≤ (D + 3 + C) * X := by
    have h₁ : 0 ≤ (D + 3 + C) * ((A + τ + S) * Φ) := by positivity
    have h₂ := mul_nonneg hC hE
    have h₃ : 0 ≤ (D + 2 + C) * ((m + h) * Φ) := by positivity
    have h₄ : 0 ≤ (D + 3) * (b * Φ) := by positivity
    rw [hX]
    linarith only [h₁, h₂, h₃, h₄, hE]
  have hSX : S * Φ ≤ X := by linarith only [hX, hE, nA, nτ, nm, nb, nh]
  have hbX : b * Φ ≤ X := by linarith only [hX, hE, nA, nτ, nm, nS, nh]
  have hrest : A * Φ + τ * Φ + E + h * Φ ≤ X := by linarith only [hX, nm, nb, nS]
  have hY₀ : 0 ≤ D + 3 + C := by positivity
  have k₁ := mul_le_mul_of_nonneg_left hY hC'
  have k₂ := mul_le_mul_of_nonneg_left hSX (mul_nonneg hC' hY₀)
  have k₃ := mul_le_mul_of_nonneg_left hbX hC
  have k₄ := mul_nonneg (mul_nonneg hC' hY₀) hX₀
  have k₅ := mul_nonneg hC hX₀
  clear_value X
  linarith only [k₁, k₂, k₃, k₄, k₅, hrest, hX₀]

end QuenchedIntermittency.OrderBlock
