module

public import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The per-shell error budget

The active readout and the gap estimates combine as in Proposition 10.3,
Step 4 (`08-separation.tex:111–115`). The exponential gap weight is retained
on the incoming excess.
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

/-- Combining the active-shell and gap estimates gives (e.sep.step). The
coefficients of the four losses are enlarged in their original dependency
order. `P` is the affine slope predicted by the active strain. -/
theorem qigrowB_step_budget {d : ℕ} (A C Cfar Ctop : ℝ)
    (hA : 0 < A) (hC : 1 ≤ C) (hfar : 0 ≤ Cfar) (_htop : 0 < Ctop) :
    ∃ C₀ Cb : ℝ, 1 ≤ C₀ ∧ 1 ≤ Cb ∧
    ∀ Cnear CJ CD : ℝ, 0 ≤ Cnear → 0 < CJ → 0 ≤ CD →
    let near := max C Ctop * Cnear
    let jcost := (1 + C) * CJ ^ 2 * max 1 Cnear
    let depth := (max C Ctop + (1 + C) * CJ ^ 2) * CD
    ∀ (L A₀ J D g : ℤ),
    let w := (3 : ℝ) ^ (-((g : ℝ) / 4))
    let l := (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - A₀))
    let p := (3 : ℝ) ^ (-(1 / 64 : ℝ) * (D : ℝ))
    let q := (3 : ℝ) ^ (-(D : ℝ) / 2)
    let j := (3 : ℝ) ^ (-(J : ℝ) / 2)
    ∀ (α δ ϖ ε K γ Eb Eprev : ℝ) (P ξb ξprev : Vec d),
    0 < α → 0 ≤ δ → 0 ≤ ϖ → 0 < K → 0 ≤ g →
    let X := K * Real.sqrt γ
    let R := Cb * (ϖ + j) + near * l + jcost * (p + q + X) + depth / K
    ε ≤ CJ * (CD * Real.sqrt γ + Cnear * p * X + X ^ 2 + q * X) →
    vecNorm (ξb - P) + Eb ≤ (A * δ + A * X * ϖ + CJ * ε) * α →
    vecNorm (ξprev - ξb) ≤ C * (Eb + α * (CD * Real.sqrt γ + X * (Cnear * l + Cfar * j))) →
    Eprev ≤ C * (w * Eb + α * (CD * Real.sqrt γ + X * (Cnear * l + Cfar * (j * w)))) →
    vecNorm (ξprev - P) ≤ (C₀ * δ + R * X) * α ∧
    Eprev ≤ (C₀ * w * δ + R * X) * α ∧
    Ctop * (CD * Real.sqrt γ + Cnear * l * X) ≤ R * X := by
  let C₀ := max 1 ((1 + C) * A)
  let Cb := max C₀ (C * Cfar)
  have hC₀ : 1 ≤ C₀ := le_max_left ..
  have hCb : 1 ≤ Cb := hC₀.trans (le_max_left ..)
  have hC₀' : (1 + C) * A ≤ C₀ := le_max_right ..
  have hCb' : C * Cfar ≤ Cb := le_max_right ..
  have hCₙ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C₀, Cb, hC₀, hCb, ?_⟩
  intro Cnear CJ CD hnear hCJ hCD near jcost depth L A₀ J D g w l p q j
    α δ ϖ ε K γ Eb Eprev P ξb ξprev hα hδ hϖ hK hg X R hε hactive hslope hexcess
  have hw₀ : 0 ≤ w := Real.rpow_nonneg (by norm_num) _
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by
      have hg' : 0 ≤ (g : ℝ) := by exact_mod_cast hg
      exact neg_nonpos.mpr (div_nonneg hg' (by norm_num)))
  have hX : 0 ≤ X := mul_nonneg hK.le (Real.sqrt_nonneg _)
  have hl : 0 ≤ l := Real.rpow_nonneg (by norm_num) _
  have hp : 0 ≤ p := Real.rpow_nonneg (by norm_num) _
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hj : 0 ≤ j := Real.rpow_nonneg (by norm_num) _
  have hroot : X / K = Real.sqrt γ := by dsimp only [X]; exact mul_div_cancel_left₀ _ hK.ne'
  let active := A * X * ϖ + CJ * (CJ * (CD * Real.sqrt γ + Cnear * p * X + X ^ 2 + q * X))
  let gap := CD * Real.sqrt γ + X * (Cnear * l + Cfar * j)
  have ha₀ : 0 ≤ active := by dsimp only [active]; positivity
  have hactive' : vecNorm (ξb - P) + Eb ≤ (A * δ + active) * α := by
    refine hactive.trans (mul_le_mul_of_nonneg_right ?_ hα.le)
    have h := mul_le_mul_of_nonneg_left hε hCJ.le
    dsimp only [active]
    linarith only [h]
  have hR : (1 + C) * active + C * gap ≤ R * X := by
    have hϖ' := mul_le_mul_of_nonneg_right (hC₀'.trans (le_max_left C₀ (C * Cfar)))
      (mul_nonneg hϖ hX)
    have hj' := mul_le_mul_of_nonneg_right hCb' (mul_nonneg hj hX)
    have hn' := mul_le_mul_of_nonneg_right (le_max_left C Ctop)
      (mul_nonneg (mul_nonneg hnear hl) hX)
    have hq' := mul_le_mul_of_nonneg_right (le_max_left 1 Cnear)
      (mul_nonneg (add_nonneg hq hX) hX)
    have hp' := mul_le_mul_of_nonneg_right (le_max_right 1 Cnear) (mul_nonneg hp hX)
    have hboost := mul_le_mul_of_nonneg_left (add_le_add hp' hq')
      (show 0 ≤ (1 + C) * CJ ^ 2 by positivity)
    have hD' := mul_le_mul_of_nonneg_right (le_max_left C Ctop)
      (mul_nonneg hCD (Real.sqrt_nonneg γ))
    have hquot : depth / K * X = depth * Real.sqrt γ := by
      rw [div_mul_eq_mul_div, mul_div_assoc, hroot]
    dsimp only [R, active, gap, near, jcost]
    simp only [add_mul, hquot]
    dsimp only [depth]
    linarith only [hϖ', hj', hn', hboost, hD']
  have hs : vecNorm (ξprev - P) ≤ vecNorm (ξprev - ξb) + vecNorm (ξb - P) := by
    simpa only [sub_add_sub_cancel] using chain_vecNorm_add_le (ξprev - ξb) (ξb - P)
  have hstep₁ : vecNorm (ξprev - P) ≤ ((1 + C) * A * δ + ((1 + C) * active + C * gap)) * α := by
    have hactive'' := mul_le_mul_of_nonneg_left hactive' hCₙ
    have hξb := mul_nonneg (sub_nonneg.mpr hC) (vecNorm_nonneg (ξb - P))
    dsimp only [gap]
    linarith only [hs, hslope, hactive'', hξb,
      mul_nonneg (add_nonneg (mul_nonneg hA.le hδ) ha₀) hα.le]
  have hstep₂ : Eprev ≤ (C * A * w * δ + ((1 + C) * active + C * gap)) * α := by
    have houter := mul_le_of_le_one_right (mul_nonneg hfar hj) hw₁
    have houter' := mul_le_mul_of_nonneg_left houter (mul_nonneg hCₙ (mul_nonneg hα.le hX))
    have hEb := (le_add_of_nonneg_left (vecNorm_nonneg (ξb - P))).trans hactive'
    have hactive₁ := mul_le_of_le_one_left (mul_nonneg ha₀ hα.le) hw₁
    have hactive₂ := mul_le_mul_of_nonneg_left hactive₁ hCₙ
    have hfold := mul_le_mul_of_nonneg_left hEb (mul_nonneg hCₙ hw₀)
    dsimp only [gap]
    linarith only [hexcess, houter', hactive₂, hfold, mul_nonneg ha₀ hα.le]
  refine ⟨hstep₁.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hC₀' hδ) hR) hα.le),
    hstep₂.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ hR) hα.le), ?_⟩
  · have hCA : C * A ≤ C₀ :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hA.le).trans hC₀'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hw₀) hδ
  · have hD' := mul_le_mul_of_nonneg_right (le_max_right C Ctop)
      (mul_nonneg hCD (Real.sqrt_nonneg γ))
    have hn' := mul_le_mul_of_nonneg_right (le_max_right C Ctop)
      (mul_nonneg (mul_nonneg hnear hl) hX)
    have hquot : depth / K * X = depth * Real.sqrt γ := by
      rw [div_mul_eq_mul_div, mul_div_assoc, hroot]
    have hnon := mul_nonneg (show 0 ≤ jcost by dsimp only [jcost]; positivity)
      (mul_nonneg (add_nonneg (add_nonneg hp hq) hX) hX)
    have hb := mul_nonneg (zero_le_one.trans hCb) (mul_nonneg (add_nonneg hϖ hj) hX)
    dsimp only [R, near]
    rw [add_mul, hquot]
    dsimp only [depth]
    linarith only [hD', hn', hnon, hb,
      mul_nonneg (show 0 ≤ (1 + C) * CJ ^ 2 by positivity) (mul_nonneg hCD (Real.sqrt_nonneg γ))]

end QuenchedIntermittency.Separation
