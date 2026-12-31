module

public import SpontaneousStochasticity.Bilinear.CenteredProduct
public import SpontaneousStochasticity.Bilinear.UpperShellDivergence
import SpontaneousStochasticity.Perturb.HolderCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The pair norm of the recentered load -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization Algsuperdiff.Section5.Support
open Homogenization MeasureTheory Pairing Perturb Set
open scoped ENNReal Matrix.Norms.Elementwise

private theorem signed_matFieldDiv {d : ℕ} {k : CoeffField d}
    (hk : ContDiff ℝ 1 k) (t : ℝ) :
    matFieldDiv (fun x => t • k x) = fun x => t • matFieldDiv k x := by
  funext x l
  rw [matFieldDiv_apply]
  change (∑ i, fderiv ℝ (fun y => t * k y i l) x (basisVec i)) =
    t * ∑ i, fderiv ℝ (fun y => k y i l) x (basisVec i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_mul ((contDiff_pi.mp (contDiff_pi.mp hk i) l).differentiable (by norm_num)
    |>.differentiableAt)]
  rfl

/-- In the pair norm, the centered upper-shell term costs the potential
seminorm times H_{n,z}/σ_n. The source Newtonian term is kept separately
with its original weight, as in sections/06-rate.tex:390–392. -/
theorem bilinear_recentered_pair_norm {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (j : OmegaReg d γ) (n : ℤ) (z : Vec d) {β σ : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β < 1) (hσ : 0 < σ) (adjoint : Bool)
    (u : Vec d → ℝ) (g : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let P := pairingHolderSeminormOn U (1 - β) u
    let G := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g)
    let H := (upperShellSize j n z).toReal
    let h : CoeffField d := fun x => (if adjoint then (-1 : ℝ) else 1) • upperShellField j n z x
    let F (x : Vec d) := g x + (u x - volumeAverage U u) • matFieldDiv h x
    IntegrableOn u U → P < ⊤ → G < ⊤ →
      holderPairNorm n β σ U u F ≤ ENNReal.ofReal
        (((3 : ℝ) ^ (-β * (n : ℝ))) * P.toReal *
            (1 + ((d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6) * H / σ) +
          σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * G.toReal) := by
  intro U P G H h F hu hP hG
  let a := (3 : ℝ) ^ n
  let r := (3 : ℝ) ^ (n + 1)
  let t : ℝ := if adjoint then -1 else 1
  let D := matFieldDiv (upperShellField j n z)
  let A := (d : ℝ) ^ 2 * a⁻¹ * H
  let B := (d : ℝ) ^ 5 * (a ^ 2)⁻¹ * H
  let C := (d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hr' : r = 3 * a := by
    dsimp only [r, a]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨_, _, hD, hDL⟩ := bilinear_upper_shell_divergence_bounds hγ j n z
  have he : matFieldDiv h = fun x => t • D x :=
    signed_matFieldDiv ((upperShellField_contDiff hγ j n z).of_le (by norm_num)) t
  have ht : ‖t‖ = 1 := by cases adjoint <;> simp [t]
  have he' (x : Vec d) : HilbertVec.ofVec (matFieldDiv h x) = t • HilbertVec.ofVec (D x) := by
    rw [he]
    exact (HilbertVec.ofVecL d).map_smul _ _
  let W (x : Vec d) := HilbertVec.ofVec ((u x - volumeAverage U u) • matFieldDiv h x)
  have hW : pairingHolderSeminormOn U (1 - β) W ≤
      ENNReal.ofReal (P.toReal * (A + ((d : ℝ) * r) * B)) := by
    refine bilinear_centered_load_holder z hr (sub_pos.mpr hβ₁) (sub_le_self _ hβ) hB
      hu hP ?_ ?_
    · intro x hx
      rw [he', norm_smul, ht, one_mul]
      exact hD x hx
    · intro x hx y hy
      rw [he', he', ← smul_sub, norm_smul, ht, one_mul]
      exact hDL x hx y hy
  have hN : 0 ≤ P.toReal * (A + ((d : ℝ) * r) * B) := by positivity
  have hWfin := hW.trans_lt ENNReal.ofReal_lt_top
  have hF : pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤
      ENNReal.ofReal (G.toReal + P.toReal * (A + ((d : ℝ) * r) * B)) := by
    apply perturb_holder_le_of_pairs
    intro x hx y hy
    have h₁ := perturb_pair_norm_le hG hx hy
    have h₂ := perturb_pair_norm_le hWfin hx hy
    have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    rw [ENNReal.toReal_ofReal hN] at hw
    change ‖HilbertVec.ofVec (F x) - HilbertVec.ofVec (F y)‖ ≤ _
    have hmap (x : Vec d) : HilbertVec.ofVec (F x) = HilbertVec.ofVec (g x) + W x :=
      (HilbertVec.ofVecL d).map_add _ _
    rw [hmap, hmap, show ∀ v w x y : HilbertVec d, v + w - (x + y) = (v - x) + (w - y)
      from fun v w x y => by abel]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ (h₂.trans
      (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))))
  have hAB : A + ((d : ℝ) * r) * B = C * a⁻¹ * H := by
    rw [hr']
    dsimp only [A, B, C]
    field_simp
  have hscale : (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * a⁻¹ =
      (3 : ℝ) ^ (-β * (n : ℝ)) := by
    dsimp only [a]
    rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  unfold holderPairNorm
  rw [show pairingHolderSeminormOn U (1 - β) u = P from rfl, ← ENNReal.ofReal_toReal hP.ne]
  refine (add_le_add le_rfl (mul_le_mul_right hF _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [hAB]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  linear_combination σ⁻¹ * P.toReal * C * H * hscale

end SpontaneousStochasticity.Bilinear
