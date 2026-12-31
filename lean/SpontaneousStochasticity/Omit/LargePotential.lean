module

public import SpontaneousStochasticity.Omit.HolderCover
public import SpontaneousStochasticity.Omit.PatchH1
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.OscillationHolder

/-! # The common Hölder potential on the large expansion cube -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Pairing Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

private theorem omission_holder_sup_distance {d : ℕ} (hd : 1 ≤ d) {U : Set (Vec d)}
    {α K : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) {f : Vec d → ℝ}
    (h : pairingHolderSeminormOn U α f ≤ ENNReal.ofReal K) :
    HolderSeminormBoundOn U α ((d : ℝ) * K) f := by
  intro x hx y hy
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hxy : euclideanDist x y ≤ (d : ℝ) * ‖x - y‖ := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  have hn := Perturb.perturb_pair_norm_le (h.trans_lt ENNReal.ofReal_lt_top) hx hy
  have hR := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hK)
  refine hn.trans ((mul_le_mul hR (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hxy hα)
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _) hK).trans ?_)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _), ← mul_assoc, mul_comm K]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hd' hα₁).trans_eq (Real.rpow_one _)) hK)
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- The large-box potential used for the load has the same weak gradient
as its stationary Sobolev version. Its normalized Hölder seminorm on
the expansion cube costs a dimension-only constant times the maximum
of the local normalized seminorms. -/
theorem exists_omission_large_holder_potential {d : ℕ} (hd : 1 ≤ d)
    (m n : ℤ) (hmn : m + 1 ≤ n) {β A : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 4) (hA : 0 ≤ A) :
    let k := (n - m - 1).toNat
    let V := Perturb.perturbGrid d (n + 1) k
    let U := fun v : V => openCube (triadicLatticePoint m v.1) ((3 : ℝ) ^ (m + 1))
    let W := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 4))
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 2))
    ∀ (u : H1Function W) (v : ∀ i, H1Function (U i)),
      (∀ i, (v i).grad =ᵐ[volumeMeasureOn (U i)] u.grad) →
      (∀ i, pairingHolderSeminormOn (U i) (1 - β) (v i).toFun ≤
        ENNReal.ofReal ((3 : ℝ) ^ (β * (m : ℝ)) * A)) →
      ∃ w : H1Function W, w.toFun =ᵐ[volumeMeasureOn W] u.toFun ∧ w.grad = u.grad ∧
        ContinuousOn w.toFun (closure Q) ∧
        pairingHolderSeminormOn Q (1 - β) w.toFun ≤
          ENNReal.ofReal (((3 : ℝ) ^ (β * ((n + 2 : ℤ) : ℝ))) * (4 * (d : ℝ) * A)) := by
  intro k V U W Q u v he hV
  let L : ℝ := (d : ℝ) * A
  let B : ℝ := (3 : ℝ) ^ (β * (m : ℝ)) * L
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hA
  have hα : 0 < 1 - β := by linarith only [hβ₁]
  have hU (i : V) : IsOpenBoundedConvexDomain (U i) := by
    change IsOpenBoundedConvexDomain (openCube _ _)
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact isOpenBoundedConvexDomain_ball _ (by positivity)
  have hk : (k : ℤ) = n - m - 1 := Int.toNat_of_nonneg (by omega)
  have hUW (i : V) : U i ⊆ W := by
    have H := Perturb.perturbGrid_cube_subset i.2
    rw [show n + 1 - (k : ℤ) - 2 = m by omega, show n + 1 - (k : ℤ) = m + 2 by omega,
      show n + 1 + 3 = n + 4 by omega] at H
    refine Set.Subset.trans ?_ H
    change openCube (triadicLatticePoint m i.1) _ ⊆ openCube (triadicLatticePoint m i.1) _
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hlocal (i : V) : HolderSeminormBoundOn (U i) (1 - β) B (v i).toFun := by
    have HH := omission_holder_sup_distance hd hα.le (by linarith only [hβ]) (by positivity) (hV i)
    convert HH using 1
    dsimp only [B, L]
    ring
  obtain ⟨w, hw, hgr, hpatch⟩ :=
    exists_omission_patched_h1 u U hU hUW v he hα (fun _ => B) (fun _ => by positivity) hlocal
  have Hb := (omission_holder_from_cover m n hmn w.toFun
    (hβ₁.trans (by norm_num)) hL (fun i hi => hpatch ⟨i, hi⟩)).2
  let Q' := openCube (0 : Vec d) (2 * (3 : ℝ) ^ (n + 2))
  have hQQ' : closure Q ⊆ Q' := by
    change closure (openCube (0 : Vec d) _) ⊆ openCube (0 : Vec d) _
    rw [Classical.closure_openCube_eq_supClosedBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    apply Metric.closedBall_subset_ball
    have hr : 0 < (3 : ℝ) ^ (n + 2) := by positivity
    linarith only [hr]
  refine ⟨w, hw, hgr, (continuousOn_of_holderBound hα (by positivity) Hb).mono hQQ', ?_⟩
  apply Perturb.perturb_holder_le_of_pairs
  intro x hx y hy
  refine (Hb x (hQQ' (subset_closure hx)) y (hQQ' (subset_closure hy))).trans ?_
  have hdist : ‖x - y‖ ≤ euclideanDist x y := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_le_norm_ofVec _
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le)
    (by positivity)).trans_eq ?_
  dsimp only [L]
  ring

end SpontaneousStochasticity.Omit
