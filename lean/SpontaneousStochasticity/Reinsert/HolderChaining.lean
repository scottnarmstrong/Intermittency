module

public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Chaining Hölder bounds on the enlarged reinsertion cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory
open scoped ENNReal

private theorem reinsertion_holder_short_pairs {d : ℕ} {R r : ℝ} (z : Vec d)
    (hR : 0 < R) (hRr : R ≤ 9 * r) {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    {f : Vec d → ℝ}
    (hshort : ∀ x ∈ openCube z R, ∀ y ∈ openCube z R,
      dist x y ≤ r / 4 → ‖f x - f y‖ ≤ A * euclideanDist x y ^ α) :
    Pairing.pairingHolderSeminormOn (openCube z R) α f ≤ ENNReal.ofReal (36 * A) := by
  apply Perturb.perturb_holder_le_of_pairs
  intro x hx y hy
  let p (i : ℕ) := AffineMap.lineMap x y ((i : ℝ) / 36)
  have hc : Convex ℝ (openCube z R) := Classical.openCube_eq_supBall z hR ▸ convex_ball _ _
  have hp (i : ℕ) (hi : i ≤ 36) : p i ∈ openCube z R :=
    hc.lineMap_mem hx hy ⟨by positivity, (div_le_one (by norm_num : (0 : ℝ) < 36)).2
      (by exact_mod_cast hi)⟩
  have hp₀ : p 0 = x := by simp [p]
  have hp₃₆ : p 36 = y := by norm_num [p]
  have hdiff (i : ℕ) : p i - p (i + 1) = (1 / 36 : ℝ) • (x - y) := by
    simp only [p, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub,
      ← sub_smul, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) / 36 - ((i : ℝ) + 1) / 36 = -(1 / 36) by ring,
      neg_smul, ← smul_neg, neg_sub]
  have hdiam : dist x y ≤ R := by
    rw [Classical.openCube_eq_supBall z hR, Metric.mem_ball] at hx hy
    linarith only [dist_triangle_right x y z, hx, hy]
  have hstep {i : ℕ} (hi : i < 36) :
      dist (f (p i)) (f (p (i + 1))) ≤ A * euclideanDist x y ^ α := by
    have hclose : dist (p i) (p (i + 1)) ≤ r / 4 := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        ← dist_eq_norm]
      linarith only [hdiam, hRr]
    have hdist : euclideanDist (p i) (p (i + 1)) ≤ euclideanDist x y := by
      rw [euclideanDist, hdiff, euclideanNorm_smul, abs_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_left (euclideanDist_nonneg _ _) (by norm_num)
    rw [dist_eq_norm]
    exact (hshort _ (hp i hi.le) _ (hp (i + 1) (by omega)) hclose).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hdist hα) hA)
  have h := dist_le_range_sum_of_dist_le (f := fun i => f (p i))
    (d := fun _ => A * euclideanDist x y ^ α) 36 hstep
  simpa only [hp₀, hp₃₆, dist_eq_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_ofNat, mul_assoc] using h

/-- A fixed finite family of rescaled and translated cubes controls the
Hölder seminorm on any concentric enlargement by a factor at most nine.
The family is chosen before the radius and function, as required for the
chaining at sections/05-contraction.tex:321 and :344. -/
theorem exists_reinsertion_holder_chaining (d : ℕ) :
    ∃ (S : Finset (Vec d)),
      ∀ (z : Vec d) (r R : ℝ), 0 < r → 0 < R → R ≤ 9 * r →
      ∀ (α : ℝ), 0 ≤ α →
      ∀ f : Vec d → ℝ,
      Pairing.pairingHolderSeminormOn (openCube z R) α f ≤
        36 * ∑ a ∈ S, Pairing.pairingHolderSeminormOn (openCube (z + r • a) r) α f := by
  classical
  obtain ⟨T, _, hT, hcover⟩ := (isCompact_closedBall (0 : Vec d) (9 / 2)).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨hT.toFinset, fun z r R hr hR hRr α hα f => ?_⟩
  let A := ∑ a ∈ hT.toFinset, Pairing.pairingHolderSeminormOn (openCube (z + r • a) r) α f
  change _ ≤ 36 * A
  by_cases hA : A = ∞
  · rw [hA, ENNReal.mul_top (by norm_num)]
    exact le_top
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_ofNat (n := 36),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36)]
  apply reinsertion_holder_short_pairs z hR hRr hα ENNReal.toReal_nonneg
  intro x hx y _ hxy
  have hxz : dist x z < R / 2 := Metric.mem_ball.mp
    (Classical.openCube_eq_supBall z hR ▸ hx)
  let x₀ := r⁻¹ • (x - z)
  have hx₀ : x₀ ∈ Metric.closedBall (0 : Vec d) (9 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖r⁻¹ • (x - z)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).2 (by linarith only [hxz, hRr])
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcover hx₀)
  obtain ⟨haT, hax⟩ := Set.mem_iUnion.mp ha
  have hax' : dist x₀ a < 1 / 4 := Metric.mem_ball.mp hax
  have hcenter : dist x (z + r • a) < r / 4 := by
    rw [dist_eq_norm] at hax' ⊢
    have he : x - (z + r • a) = r • (x₀ - a) := by
      rw [smul_sub, show r • x₀ = x - z by dsimp [x₀]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left hax' hr).trans_eq (by ring)
  let U := openCube (z + r • a) r
  have hxU : x ∈ U := by
    rw [show U = Metric.ball (z + r • a) (r / 2) from Classical.openCube_eq_supBall _ hr,
      Metric.mem_ball]
    linarith only [hcenter, hr]
  have hyU : y ∈ U := by
    rw [show U = Metric.ball (z + r • a) (r / 2) from Classical.openCube_eq_supBall _ hr,
      Metric.mem_ball]
    linarith only [dist_triangle y x (z + r • a), dist_comm y x, hcenter, hxy]
  have hle : Pairing.pairingHolderSeminormOn U α f ≤ A :=
    Finset.single_le_sum (f := fun b => Pairing.pairingHolderSeminormOn (openCube (z + r • b) r) α f)
      (fun _ _ => zero_le) (hT.mem_toFinset.mpr haT)
  refine (Perturb.perturb_pair_norm_le (hle.trans_lt (lt_top_iff_ne_top.mpr hA)) hxU hyU).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hA hle)
    (Real.rpow_nonneg (euclideanDist_nonneg x y) _)

/-- Chaining preserves the probability moment of the normalized Hölder
seminorm in sections/05-contraction.tex:321 and :344. A common bound is only
needed for the finitely many observation cubes. -/
theorem exists_reinsertion_holder_chaining_moment (d : ℕ) :
    ∃ (S : Finset (Vec d)),
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}, 1 ≤ p →
      ∀ (z : Vec d) (r R : ℝ), 0 < r → 0 < R → R ≤ 9 * r →
      ∀ (α : ℝ), 0 ≤ α →
      ∀ (c C : ℝ≥0∞) (f : Ω → Vec d → ℝ),
      let N := fun U ω => c * Pairing.pairingHolderSeminormOn U α (f ω)
      let V := openCube z R
      let U := fun a => openCube (z + r • a) r
      AEMeasurable (N V) μ →
      (∀ a ∈ S, MemLp (N (U a)) p μ ∧ eLpNorm (N (U a)) p μ ≤ C) →
      MemLp (N V) p μ ∧ eLpNorm (N V) p μ ≤ 36 * (S.card : ℝ≥0∞) * C := by
  obtain ⟨S, hS⟩ := exists_reinsertion_holder_chaining d
  refine ⟨S, ?_⟩
  intro Ω _ μ p hp z r R hr hR hRr α hα c C f N V U hmeas hloc
  let T := ∑ a ∈ S, N (U a)
  have hT : MemLp T p μ := memLp_finsetSum' S fun a ha => (hloc a ha).1
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (g := T) (c := 36)
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => show ‖N V ω‖ₑ ≤ _ from by
      simp only [enorm_eq_self, T, Finset.sum_apply, N, ← Finset.mul_sum]
      rw [mul_left_comm (36 : ℝ≥0∞) c]
      gcongr
      exact hS z r R hr hR hRr α hα (f ω))
  have hsum : eLpNorm T p μ ≤ (S.card : ℝ≥0∞) * C := by
    refine (eLpNorm_sum_le hp).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (fun a ha => (hloc a ha).2)
  exact ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top (by norm_num) hT.eLpNorm_lt_top)),
    (hn.trans (by gcongr)).trans_eq (mul_assoc ..).symm⟩

end SpontaneousStochasticity.Reinsert
