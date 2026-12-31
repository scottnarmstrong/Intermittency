module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Analysis.MeanInequalities

/-! # The elementary directional bounds on the spatial observation. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped BigOperators

namespace AZCondensed.Local

private theorem vecNorm_le_coordinate_abs_sum {d : ℕ} (x : Vec d) :
    Book.Ch02.vecNorm x ≤ ∑ l, |x l| := by
  apply (sq_le_sq₀ (Book.Ch02.vecNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
  simp_rw [← pow_two]
  simpa only [sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun l ↦ |x l|)
      fun _ _ ↦ abs_nonneg _)

private theorem finiteLp_sum_le {ι κ : Type*} (s : Finset ι) (I : Finset κ)
    (f : κ → ι → ℝ) {p : ℝ} (hp : 1 ≤ p) (hf : ∀ l i, 0 ≤ f l i) :
    (∑ i ∈ s, (∑ l ∈ I, f l i) ^ p) ^ (1 / p) ≤
      ∑ l ∈ I, (∑ i ∈ s, f l i ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction I using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | insert l I hl hI =>
    simp only [Finset.sum_insert hl]
    refine (Real.Lp_add_le_of_nonneg s (f := f l) (g := fun i ↦ ∑ l ∈ I, f l i)
      hp (fun i _ ↦ hf l i) (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hf k i)).trans ?_
    exact add_le_add_right hI _

private theorem finiteLp_observation_bounds {ι : Type*} {d : ℕ} (s : Finset ι)
    (η : ι → Vec d) (ξ : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    ((∑ k ∈ s, |vecDot (η k) ξ| ^ p) / (s.card : ℝ)) ^ (1 / p) ≤
      Book.Ch02.vecNorm ξ * ((∑ k ∈ s, Book.Ch02.vecNorm (η k) ^ p) / (s.card : ℝ)) ^ (1 / p) ∧
    Book.Ch02.vecNorm ξ * ((∑ k ∈ s, Book.Ch02.vecNorm (η k) ^ p) / (s.card : ℝ)) ^ (1 / p) ≤
      Book.Ch02.vecNorm ξ * ∑ l : Fin d, ((∑ k ∈ s, |η k l| ^ p) / (s.card : ℝ)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  let N := Book.Ch02.vecNorm ξ
  have hN : 0 ≤ N := Book.Ch02.vecNorm_nonneg _
  have hn (k : ι) : 0 ≤ Book.Ch02.vecNorm (η k) := Book.Ch02.vecNorm_nonneg _
  constructor
  · calc
      _ ≤ ((∑ k ∈ s, (N * Book.Ch02.vecNorm (η k)) ^ p) / (s.card : ℝ)) ^ (1 / p) := by
        apply Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        apply div_le_div_of_nonneg_right _ hd
        refine Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        rw [mul_comm]
        exact Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm _ _
      _ = _ := by
        simp_rw [Real.mul_rpow hN (hn _)]
        rw [← Finset.mul_sum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hN _)
          (div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hn k) _) hd),
          ← Real.rpow_mul hN, mul_one_div_cancel hp0.ne', Real.rpow_one]
  · apply mul_le_mul_of_nonneg_left _ hN
    rw [Real.div_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hn k) _) hd]
    simp_rw [Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hd]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hd _)
    calc
      _ ≤ (∑ k ∈ s, (∑ l : Fin d, |η k l|) ^ p) ^ (1 / p) := by
        apply Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hn k) _) _ (by positivity)
        exact Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (hn k)
          (vecNorm_le_coordinate_abs_sum _) hp0.le
      _ ≤ _ := finiteLp_sum_le s Finset.univ (fun l k ↦ |η k l|) hp
        (fun _ _ ↦ abs_nonneg _)

/-- Equation (6.6). For either observation, the directional moment is bounded by the moment of the
vector observation and then by the sum of its coordinate moments. -/
theorem _root_.AZCondensed.affine_observation_average_bounds_of_inputs
    (observation_vector_dot : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n j : ℤ) (hj : n + 2 ≤ j) (p : ℝ) (hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
    let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2) fun x ↦
      |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
        (harmonicCubeGrad M y j ω ζ)| ^ p
    let η := fun x ↦ observationVector M n e' obs y j x ω
    T ξ ^ (1 / p) =
      (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
    T ξ ^ (1 / p) ≤ Book.Ch02.vecNorm ξ *
      (latticeAverage y n (j - 2) (fun x ↦ Book.Ch02.vecNorm (η x) ^ p)) ^ (1 / p) ∧
    (latticeAverage y n (j - 2) (fun x ↦ Book.Ch02.vecNorm (η x) ^ p)) ^ (1 / p) *
      Book.Ch02.vecNorm ξ ≤
      Book.Ch02.vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p) := by
  classical
  intro y T η
  have hp₁ : 1 ≤ p := (by norm_num : (1 : ℝ) ≤ 2).trans hp
  have hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ (j - 2) • fun i ↦ (k i : ℝ) := ⟨z, rfl⟩
  have hn : n ≤ j - 2 := by omega
  let s := latticeCubeFinset d n (j - 2)
  have hs : cellIndex d n (j - 2) = (s : Set (Fin d → ℤ)) := by
    ext k
    exact (mem_latticeCubeFinset_iff hn k).symm
  let x (k : Fin d → ℤ) := y + triadicLatticePoint n k
  have haverage (f : Vec d → ℝ) :
      latticeAverage y n (j - 2) f = (∑ k ∈ s, f (x k)) / (s.card : ℝ) := by
    unfold latticeAverage
    rw [hs, Set.ncard_coe_finset, finsum_mem_eq_finite_toFinset_sum _ s.finite_toSet]
    rw [Finset.finite_toSet_toFinset]
    rfl
  have hdot (v : Vec d) (k : Fin d → ℤ) (hk : k ∈ s) :
      vecDot (η (x k)) v =
        observationValue n e' obs (x k)
          (shrinkingAverageLimit (harmonicCubeFun M y j ω v))
          (harmonicCubeGrad M y j ω v) := by
    apply observation_vector_dot M n j y (x k) e' v hj hy ?_ ?_ obs (fun _ ↦ he') ω
    · obtain ⟨b, hb⟩ := hy
      have h := Set.mem_range_self k (f := fun k ↦ triadicLatticePoint (j - 2) b +
        triadicLatticePoint n k)
      rw [Prelim.range_latticePoint_add_eq hn b] at h
      obtain ⟨q, hq⟩ := h
      exact ⟨q, (show x k = triadicLatticePoint n q from by change y + triadicLatticePoint n k = _; rw [hb]; exact hq.symm)⟩
    · have h : k ∈ cellIndex d n (j - 2) := hs.symm ▸ hk
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
      simpa only [vadd_eq_add, x, neg_add_cancel_left] using
        (show triadicLatticePoint n k ∈ openCubeSet (originCube d (j - 2)) from h)
  have hT (v : Vec d) : T v =
      (∑ k ∈ s, |vecDot (η (x k)) v| ^ p) / (s.card : ℝ) := by
    unfold T
    rw [haverage]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hdot v k hk]
  refine ⟨by rw [hT, haverage], ?_, ?_⟩
  · rw [hT, haverage]
    exact (finiteLp_observation_bounds s (fun k ↦ η (x k)) ξ hp₁).1
  · rw [mul_comm _ (Book.Ch02.vecNorm ξ)]
    simp_rw [hT, haverage, vecDot_single_right]
    exact (finiteLp_observation_bounds s (fun k ↦ η (x k)) ξ hp₁).2

end AZCondensed.Local
