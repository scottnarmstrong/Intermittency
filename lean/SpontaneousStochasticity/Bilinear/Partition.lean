module

public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Bilinear.PartitionBump
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Deterministic.CoarseCaccioppoli.EnergyBridge.QuantitativeCutoff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The finite interior subfamily of the smooth cell partition -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory PairingScaling Set
open scoped ENNReal NNReal

private theorem affine_bump_support {d : ℕ} {ψ : Vec d → ℝ} {a : ℝ} (ha : 0 < a)
    (z : Vec d) (hψ : tsupport ψ ⊆ openCube 0 1) (c : ℝ) :
    tsupport (fun x => c * ψ (a⁻¹ • (x - z))) ⊆ openCube z a := by
  have hg : Continuous (fun x : Vec d => a⁻¹ • (x - z)) :=
    (continuous_id.sub (continuous_const (y := z))).const_smul (a⁻¹ : ℝ)
  intro x hx
  have ht := tsupport_comp_subset (g := fun w : ℝ => c * w) (mul_zero c)
    (ψ ∘ fun x => a⁻¹ • (x - z)) hx
  have hm := hψ (tsupport_comp_subset_preimage ψ hg ht)
  rw [Classical.openCube_eq_supBall _ (by norm_num : (0 : ℝ) < 1), Metric.mem_ball,
    dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)] at hm
  rw [Classical.openCube_eq_supBall _ ha, Metric.mem_ball, dist_eq_norm]
  have h := (inv_mul_lt_iff₀ ha).mp hm
  simpa only [div_eq_mul_inv, one_mul] using h

private theorem affine_bump_test_bound {d : ℕ} {ψ : Vec d → ℝ} (hc : ContDiff ℝ 1 ψ)
    {K : ℝ≥0} (hK : LipschitzWith K ψ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (n : ℤ) (z : Vec d) :
    let a := (3 : ℝ) ^ n
    let c := ((2 : ℝ) ^ d)⁻¹
    let χ (x : Vec d) := c * ψ (a⁻¹ • (x - z))
    ContDiff ℝ 1 χ ∧ pairingTestSize n χ ≤ ENNReal.ofReal (c + (d : ℝ) * c * K) := by
  intro a c χ
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have haff : ContDiff ℝ 1 (fun x : Vec d => a⁻¹ • (x - z)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  refine ⟨contDiff_const.mul (hc.comp haff), ?_⟩
  have hlip (x y : Vec d) :
      dist (χ x) (χ y) ≤ (c * (K : ℝ) * a⁻¹) * dist x y := by
    have h := hK.dist_le_mul (a⁻¹ • (x - z)) (a⁻¹ • (y - z))
    have he : (x - z) - (y - z) = x - y := by abel
    simp only [dist_eq_norm, ← smul_sub, he, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ha.le)] at h
    change dist (c * ψ (a⁻¹ • (x - z))) (c * ψ (a⁻¹ • (y - z))) ≤ _
    rw [dist_eq_norm, dist_eq_norm x y, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hcp]
    exact (mul_le_mul_of_nonneg_left h hcp).trans_eq (by ring)
  have hderiv (x : Vec d) : ‖fderiv ℝ χ x‖ ≤ c * (K : ℝ) * a⁻¹ :=
    norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul
      (K := ⟨c * (K : ℝ) * a⁻¹, by positivity⟩) hlip)
  have hgrad (x : Vec d) :
      euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤
        (d : ℝ) * (c * (K : ℝ) * a⁻¹) := by
    rw [euclideanNorm_eq_norm_ofVec]
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    exact ((fderiv ℝ χ x).le_opNorm _).trans (by
      rw [show ‖basisVec i‖ = 1 from Homogenization.norm_basisVec i, mul_one]
      exact hderiv x)
  have hval (x : Vec d) : |χ x| ≤ c := by
    have h := hψ (a⁻¹ • (x - z))
    change |c * ψ (a⁻¹ • (x - z))| ≤ c
    rw [abs_of_nonneg (mul_nonneg hcp h.1)]
    exact mul_le_of_le_one_right hcp h.2
  unfold pairingTestSize
  change (⨆ x, ENNReal.ofReal |χ x|) +
    ENNReal.ofReal a * (⨆ x, ENNReal.ofReal (euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)))) ≤ _
  refine (add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (hval x))
    (mul_le_mul_right (iSup_le fun x => ENNReal.ofReal_le_ofReal (hgrad x)) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add hcp (by positivity)]
  congr 1
  field_simp

private theorem interior_centers_finite {d : ℕ} {a R : ℝ} (ha : 0 < a)
    (z : (Fin d → ℤ) → Vec d) (hz : ∀ k i, z k i = a / 3 * (k i : ℝ)) :
    {k | openCube (z k) (9 * a) ⊆ openCube 0 R}.Finite := by
  classical
  let B : ℤ := ⌈R / (2 * (a / 3))⌉
  refine (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-B) B)).finite_toSet.subset ?_
  intro k hk
  have hmem : z k ∈ openCube (z k) (9 * a) := by
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hq := hk hmem
  apply Fintype.mem_piFinset.2
  intro i
  have hi := hq i (mem_univ i)
  change 0 - R / 2 < z k i ∧ z k i < 0 + R / 2 at hi
  rw [hz] at hi
  apply Finset.mem_Icc.2
  have hB : R / (2 * (a / 3)) ≤ (B : ℝ) := Int.le_ceil _
  have hmul := (div_le_iff₀ (show 0 < 2 * (a / 3) by positivity)).mp hB
  have hapos : 0 < a / 3 := div_pos ha (by norm_num)
  constructor
  · have hh : -(B : ℝ) ≤ (k i : ℝ) := by
      apply le_of_mul_le_mul_left _ hapos
      linarith only [hi.1, hmul]
    exact_mod_cast hh
  · have hh : (k i : ℝ) ≤ (B : ℝ) := by
      apply le_of_mul_le_mul_left _ hapos
      linarith only [hi.2, hmul]
    exact_mod_cast hh

/-- The source cell grid and weights, with precisely the enlarged cubes
contained in the parent selected as interior cells. The residual is
nonnegative everywhere and is zero on the interior core. -/
theorem bilinear_interior_partition (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ openCube 0 1 ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ closure (openCube 0 (3⁻¹ : ℝ)), ψ x = 1) ∧
      ∀ (n : ℤ) (R : ℝ),
        let a := (3 : ℝ) ^ n
        let z (k : Fin d → ℤ) : Vec d := fun i => a / 3 * (k i : ℝ)
        let χ (k : Fin d → ℤ) (x : Vec d) := ((2 : ℝ) ^ d)⁻¹ * ψ (a⁻¹ • (x - z k))
        (∀ x, (∑' k, ψ (a⁻¹ • (x - z k))) = (2 : ℝ) ^ d) ∧
        (∀ k, ContDiff ℝ 1 (χ k) ∧ HasCompactSupport (χ k) ∧
          tsupport (χ k) ⊆ openCube (z k) a ∧ pairingTestSize n (χ k) ≤ ENNReal.ofReal C) ∧
        ∃ Z : Finset (Fin d → ℤ),
          (∀ k, k ∈ Z ↔ openCube (z k) (9 * a) ⊆ openCube 0 R) ∧
          (∀ x, ∑ k ∈ Z, χ k x ≤ 1) ∧
          (∀ x ∈ openCube 0 (R - 18 * a), ∑ k ∈ Z, χ k x = 1) := by
  classical
  obtain ⟨ψ, hcont, hcompact, hsupp, hval, hone, hsum⟩ := bilinear_partition_bump d
  have hcont₁ : ContDiff ℝ 1 ψ := hcont.of_le (by norm_num)
  obtain ⟨K₀, hK₀⟩ := (hcompact.fderiv ℝ).exists_bound_of_continuous
    (hcont₁.continuous_fderiv (by norm_num))
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  have hK : LipschitzWith K ψ :=
    lipschitzWith_of_nnnorm_fderiv_le (hcont₁.differentiable (by norm_num))
      (fun x => (hK₀ x).trans (le_max_left _ _))
  let c := ((2 : ℝ) ^ d)⁻¹
  have hcp : 0 < c := by dsimp [c]; positivity
  refine ⟨c + d * c * K, by positivity, ψ, hcont, hcompact, hsupp, hval, hone, ?_⟩
  intro n R a z χ
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hψ (x : Vec d) :
      (∑' k, ψ (a⁻¹ • (x - z k))) = (2 : ℝ) ^ d := by
    have he (k : Fin d → ℤ) :
        a⁻¹ • (x - z k) = fun i => (a⁻¹ • x) i - (k i : ℝ) / 3 := by
      ext i
      change a⁻¹ * (x i - a / 3 * (k i : ℝ)) = a⁻¹ * x i - (k i : ℝ) / 3
      field_simp
    simp_rw [he]
    exact hsum (a⁻¹ • x)
  have hχ (k : Fin d → ℤ) : tsupport (χ k) ⊆ openCube (z k) a :=
    affine_bump_support ha _ hsupp c
  refine ⟨hψ, fun k => ?_, ?_⟩
  · obtain ⟨hdiff, hsize⟩ := affine_bump_test_bound hcont₁ hK hval n (z k)
    have ht := hχ k
    rw [Classical.openCube_eq_supBall _ ha] at ht
    exact ⟨hdiff, (isCompact_closedBall (z k) (a / 2)).of_isClosed_subset (isClosed_tsupport _)
      (ht.trans Metric.ball_subset_closedBall), hχ k, hsize⟩
  · let T := {k | openCube (z k) (9 * a) ⊆ openCube 0 R}
    let hT : T.Finite := interior_centers_finite ha z (fun _ _ => rfl)
    have hχsum (x : Vec d) : ∑' k, χ k x = 1 := by
      simp only [χ, tsum_mul_left, hψ, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
    refine ⟨hT.toFinset, fun k => hT.mem_toFinset, ?_, ?_⟩
    · intro x
      have hsumable : Summable (fun k => χ k x) := by
        by_contra hn
        have h := hχsum x
        rw [tsum_eq_zero_of_not_summable hn] at h
        exact zero_ne_one h
      exact (Summable.sum_le_tsum _ (fun k _ => mul_nonneg hcp.le (hval _).1) hsumable).trans_eq (hχsum x)
    · intro x hx
      rw [← hχsum x]
      symm
      apply tsum_eq_sum
      intro k hk
      by_contra hn
      have hcore : 0 < R - 18 * a := by
        have h := hx 0 (mem_univ 0)
        change 0 - (R - 18 * a) / 2 < x 0 ∧ x 0 < 0 + (R - 18 * a) / 2 at h
        linarith only [h.1, h.2]
      have hR : 0 < R := by linarith only [hcore, ha]
      have hdist : dist x (z k) < a / 2 := by
        rw [← Metric.mem_ball, ← Classical.openCube_eq_supBall _ ha]
        exact hχ k (subset_closure hn)
      have hcx : dist x 0 < (R - 18 * a) / 2 := by
        rwa [Classical.openCube_eq_supBall _ hcore, Metric.mem_ball] at hx
      apply hk
      apply hT.mem_toFinset.2
      intro y hy
      rw [Classical.openCube_eq_supBall _ (show 0 < 9 * a by positivity), Metric.mem_ball] at hy
      rw [Classical.openCube_eq_supBall _ hR, Metric.mem_ball]
      have h₁ := dist_triangle y (z k) 0
      have h₂ := dist_triangle (z k) x 0
      rw [dist_comm (z k) x] at h₂
      linarith only [hy, hdist, hcx, h₁, h₂, ha]

end SpontaneousStochasticity.Bilinear
